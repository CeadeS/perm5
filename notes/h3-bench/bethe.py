#!/usr/bin/env python3
"""Multi-class density evolution and Bethe/potential threshold for the (coupled) irregular
rateless IBLT, d -> infinity, closed form, high precision (mpmath).

Model (continuum limit, same as notes/nacht-2026-12-20/h3b/de_potential.py):
  classes r with mass pi_r and beta_r (SIGCOMM'24 Sec. 8 profile times a scale s),
  cell at relative stream position t=c/d in (0, gamma], class-r item hits it w.p. ~ 1/(beta_r d t).
  K = sum_r pi_r/beta_r, edge weights w_r = (pi_r/beta_r)/K.
  Cell at t: Poisson(K/t) neighbours.  x = edge-perspective prob. that an item is unresolved.
  g(x) := -E1(K x/gamma)          (minus the integrated resolving hazard, increasing in x)
  f(v) := sum_r w_r exp(v/beta_r) (item side; class r unresolved w.p. exp(v/beta_r))
  DE:  x <- h(x) = f(g(x)).   The classes enter only through the scalar v, so the
  multi-class system is exactly a scalar admissible system (f, g increasing).
Spatially coupled chain (window w, cells average x linearly, items average g):
  x_i <- (1/w) sum_j f( (1/w) sum_k g( x_{i+j-k} ) )  -> standard potential (Yedla et al. 2014)
  U(x) = x g(x) - G(x) - F(g(x)) = int_0^x (z - f(g(z))) g'(z) dz,
  which here has the closed form
  U(x; gamma) = (gamma/K) (1 - exp(-K x/gamma)) - sum_r w_r beta_r exp(-E1(K x/gamma)/beta_r).
Thresholds:
  gamma_BP  = inf{gamma : x > h(x) for all x in (0,1]}       (uncoupled BP; tangency x=h, h'=1)
  gamma_pot = inf{gamma : U(x;gamma) > 0 for all x in (0,1]}  (coupled, threshold saturation;
              at gamma_pot the nonzero fixed point x=h(x) has U=0)
"""
import mpmath as mp

mp.mp.dps = 40
IRR = [(0.18, 0.11), (0.56, 0.68), (0.26, 0.82)]


def mk(scale):
    cl = [(p, b * scale) for p, b in IRR]
    K = sum(p / b for p, b in cl)
    w = [(p / b) / K for p, b in cl]
    be = [b for _, b in cl]
    return K, w, be


def h(x, g, K, w, be):
    e = mp.e1(K * x / g)
    return sum(wr * mp.exp(-e / br) for wr, br in zip(w, be))


def dh(x, g, K, w, be):
    e = mp.e1(K * x / g)
    return sum(wr / br * mp.exp(-e / br) for wr, br in zip(w, be)) * mp.exp(-K * x / g) / x


def U(x, g, K, w, be):
    z = K * x / g
    return (g / K) * (1 - mp.exp(-z)) - sum(wr * br * mp.exp(-mp.e1(z) / br) for wr, br in zip(w, be))


def grid(n=4000):
    # log grid on (1e-30, 1e-3) + linear grid on [1e-3, 1]
    a = [mp.mpf(10) ** (-30 + 27 * i / (n // 2)) for i in range(n // 2)]
    b = [mp.mpf('1e-3') + (1 - mp.mpf('1e-3')) * i / (n // 2) for i in range(n // 2 + 1)]
    return a + b


XS = grid()


def bp_ok(g, P):
    return all(x - h(x, g, *P) > 0 for x in XS)


def pot_ok(g, P):
    return all(U(x, g, *P) > 0 for x in XS)


def bisect(ok, P, lo, hi, it=45):
    for _ in range(it):
        mid = (lo + hi) / 2
        if ok(mid, P):
            hi = mid
        else:
            lo = mid
    return lo, hi


def refine_bp(g0, P):
    # tangency: x = h(x), h'(x) = 1
    xs = [x for x in XS[::5] if x > mp.mpf('1e-8')]
    x0 = min(xs, key=lambda x: (x - h(x, g0, *P)) / x)
    sol = mp.findroot(lambda x, g: [x - h(x, g, *P), dh(x, g, *P) - 1], (x0, g0))
    return sol[1], sol[0]


def refine_pot(g0, P):
    xs = [x for x in XS[::5] if x > mp.mpf('1e-8')]
    x0 = min(xs, key=lambda x: U(x, g0, *P) / x)
    sol = mp.findroot(lambda x, g: [x - h(x, g, *P), U(x, g, *P)], (x0, g0))
    return sol[1], sol[0]


if __name__ == '__main__':
    print("| profile | K | gamma_BP | x* (BP tangency) | gamma_pot | x* (U=0) | grid check |")
    print("|---|---|---|---|---|---|---|")
    for s in [1.0, 0.9, 0.75]:
        P = mk(s)
        lo, hi = bisect(bp_ok, P, mp.mpf(1), mp.mpf(3), it=30)
        gb, xb = refine_bp(hi, P)
        lo2, hi2 = bisect(pot_ok, P, mp.mpf(1), mp.mpf(3), it=30)
        gp, xp = refine_pot(hi2, P)
        # independent check: global grid + fine local grid around the critical x, gamma +- 1e-9
        eps = mp.mpf('1e-9')
        def ok_local(fun, g, xc):
            loc = [xc + (i - 1000) * mp.mpf('1e-5') for i in range(2001)]
            return all(fun(x, g) > 0 for x in XS + loc if 0 < x <= 1)
        fu = lambda x, g: U(x, g, *P)
        fb = lambda x, g: x - h(x, g, *P)
        chk = ok_local(fu, gp + eps, xp) and fu(xp, gp - eps) < 0 and ok_local(fb, gb + eps, xb) and fb(xb, gb - eps) < 0
        print(f"| IRR x{s} | {mp.nstr(P[0], 6)} | {mp.nstr(gb, 10)} | {mp.nstr(xb, 6)} | "
              f"{mp.nstr(gp, 10)} | {mp.nstr(xp, 6)} | {'ok' if chk else 'MISMATCH'} |", flush=True)
