"""Independent check of the closed-form potential (notes/h3-bench/bethe.py).
U(x) := int_0^x (z - h(z)) g'(z) dz with g(z) = -E1(K z/gamma), h = f(g), f(v) = sum w_r exp(v/beta_r).
Checks: (1) closed form == numerical integral; (2) U' == (x-h) g'; (3) at gamma_pot the zero of U
is a fixed point x=h(x) (Maxwell point); (4) Legendre form Psi(x)=int f^{-1} - int g agrees with U at fixed points."""
import mpmath as mp
mp.mp.dps = 30
IRR = [(0.18, 0.11), (0.56, 0.68), (0.26, 0.82)]
s = mp.mpf('0.9')
cl = [(mp.mpf(p), mp.mpf(b) * s) for p, b in IRR]
K = sum(p / b for p, b in cl); w = [(p / b) / K for p, b in cl]; be = [b for _, b in cl]
g = lambda z, G: -mp.e1(K * z / G)
gp = lambda z, G: mp.exp(-K * z / G) / z
f = lambda v: sum(wr * mp.exp(v / br) for wr, br in zip(w, be))
h = lambda z, G: f(g(z, G))
Uc = lambda x, G: (G / K) * (1 - mp.exp(-K * x / G)) - sum(wr * br * mp.exp(-mp.e1(K * x / G) / br) for wr, br in zip(w, be))
Un = lambda x, G: mp.quad(lambda z: (z - h(z, G)) * gp(z, G), [0, x / 1000, x / 10, x])
G0 = mp.mpf('1.012382263')
for x in ['0.01', '0.3', '0.88', '1']:
    x = mp.mpf(x)
    d = mp.diff(lambda y: Uc(y, G0), x)
    print('x', x, 'closed', mp.nstr(Uc(x, G0), 12), 'quad', mp.nstr(Un(x, G0), 12), "U' num", mp.nstr(d, 10), 'formula', mp.nstr((x - h(x, G0)) * gp(x, G0), 10))
# gamma_pot: find G such that min_{x in (0,1]} U = 0 at a fixed point
def zero_fp(G):
    xs = mp.findroot(lambda x: x - h(x, G), mp.mpf('0.88'))
    return xs, Uc(xs, G)
Gp = mp.findroot(lambda G: zero_fp(G)[1], mp.mpf('1.0124'))
xs, u = zero_fp(Gp)
print('gamma_pot', mp.nstr(Gp, 15), 'x*', mp.nstr(xs, 10), 'U(x*)', mp.nstr(u, 5), 'h(x*)-x*', mp.nstr(h(xs, Gp) - xs, 5))
# Legendre/variational potential Psi(x) = int_0^x f^{-1} - int_0^x g ; at fixed points equals U
finv = lambda x: mp.findroot(lambda v: f(v) - x, mp.log(x) * be[2])
Psi = lambda x, G: mp.quad(finv, [0, x / 1000, x]) - mp.quad(lambda z: g(z, G), [0, x / 1000, x])
print('Psi(x*)', mp.nstr(Psi(xs, Gp), 10), 'U(x*)', mp.nstr(u, 10))
# BP threshold check
Gb = mp.findroot(lambda G: min(z - h(z, G) for z in [mp.mpf(i) / 400 for i in range(1, 401)]), mp.mpf('1.168'))
print('gamma_BP approx (grid)', mp.nstr(Gb, 8))
