#!/usr/bin/env python3
"""Deterministic density evolution (d -> large, continuum in the window coordinate u) of the coupled
irregular rateless IBLT with the exact epoch structure of notes/nacht-2026-12-20/h3b/sc_nb.py (base_open):
classes IRR x0.9, epochs [0,32), [32,96), [96,224), ... (dyadic), L_e = round(w / min(1, A (c_mid+32)^(-1/3))),
A=1.5, w=3, S_e = L_e + w - 1 (open), per-segment thinning p_r(c) = (L_e/w)/(1+beta_r c).

State: x_r(u) = prob. that a class-r key at window position u is unresolved (u-grid of N points).
Cell at index c in segment s of epoch e:   Lambda(c,s) = (d/w) sum_r pi_r p0_r(c) sum_{b in B(s)} X_{r,b},
   X_{r,b} = mean of x_r over u-bin b = floor(u L_e), B(s) = {s-w+1..s} cap [0, L_e),  p0_r = 1/(1+beta_r c).
Key (class r, bin b): hazard from epoch e = sum_{k<w} (1/S_e) int_{epoch} (L_e/w) p0_r(c) exp(-Lambda(c,b+k)) dc.
First epoch [0,32) uncoupled, exact sum over cells with global means.  x_r(u) = exp(-sum of hazards).
The stream is cut at c = gamma d (the last epoch truncated, uniformly over segments).
Success: expected number of unresolved keys d * sum_r pi_r mean_u x_r < 0.5.
"""
import math, sys, time
import numpy as np
from numba import njit

IRR = [(0.18, 0.11), (0.56, 0.68), (0.26, 0.82)]
GL_X, GL_W = np.polynomial.legendre.leggauss(12)


def epochs(Mmax, A=1.5, al=1 / 3, w=3, c0=32):
    ep = []
    start, step = 0, c0
    while start < Mmax:
        end = min(Mmax, start + step)
        if start == 0:
            ep.append((0, end, 1, 0))
        else:
            cm = 0.5 * (start + end)
            W = min(1.0, A * (cm + c0) ** (-al))
            L = max(1, int(round(w / W)))
            ep.append((start, end, L, L + w - 1))
        start = end
        step = step * 2 if start >= c0 else c0
    return ep


@njit(cache=True)
def iterate(x, d, pi, beta, ep_a, ep_b, ep_L, ep_S, gx, gw, w, maxit, tol_succ, H):
    R, N = x.shape
    nE = ep_a.shape[0]
    for it in range(maxit):
        H[:, :] = 0.0
        # global means for the uncoupled first epoch
        mg = np.zeros(R)
        for r in range(R):
            mg[r] = x[r].mean()
        for c in range(int(ep_b[0])):
            lam = 0.0
            for r in range(R):
                lam += d * pi[r] * mg[r] / (1.0 + beta[r] * c)
            el = math.exp(-lam)
            for r in range(R):
                hz = el / (1.0 + beta[r] * c)
                for j in range(N):
                    H[r, j] += hz
        for e in range(1, nE):
            a = ep_a[e]; b = ep_b[e]; L = ep_L[e]; S = ep_S[e]
            if a >= b:
                continue
            # bin means
            X = np.zeros((R, L))
            cnt = np.zeros(L)
            for j in range(N):
                bb = int((j + 0.5) / N * L)
                cnt[bb] += 1.0
                for r in range(R):
                    X[r, bb] += x[r, j]
            for bb in range(L):
                for r in range(R):
                    X[r, bb] /= cnt[bb]
            # per segment hazard per class (quadrature in log c over [a, b])
            hz = np.zeros((R, S))
            la = math.log(a); lb = math.log(b)
            for s in range(S):
                Y = np.zeros(R)
                for k in range(w):
                    bb = s - k
                    if bb >= 0 and bb < L:
                        for r in range(R):
                            Y[r] += X[r, bb]
                for q in range(gx.shape[0]):
                    lc = 0.5 * (la + lb) + 0.5 * (lb - la) * gx[q]
                    c = math.exp(lc)
                    jac = 0.5 * (lb - la) * gw[q] * c
                    lam = 0.0
                    for r in range(R):
                        lam += (d / w) * pi[r] * Y[r] / (1.0 + beta[r] * c)
                    el = math.exp(-lam)
                    for r in range(R):
                        hz[r, s] += jac * (L / w) / S * el / (1.0 + beta[r] * c)
            for j in range(N):
                bb = int((j + 0.5) / N * L)
                for r in range(R):
                    acc = 0.0
                    for k in range(w):
                        acc += hz[r, bb + k]
                    H[r, j] += acc
        dmax = 0.0
        tot = 0.0
        for r in range(R):
            for j in range(N):
                nx = math.exp(-H[r, j])
                if nx > x[r, j]:
                    nx = x[r, j]  # monotone from above (guards quadrature noise)
                dd = x[r, j] - nx
                if dd > dmax:
                    dmax = dd
                x[r, j] = nx
                tot += pi[r] * nx
        tot = tot / N * d
        if tot < tol_succ:
            return it + 1, tot, dmax, 1
        if dmax < 1e-13:
            return it + 1, tot, dmax, 0
    return maxit, tot, dmax, -1


def run(d, gamma, N, scale=0.9, maxit=200000, uncoupled=False):
    pi = np.array([p for p, _ in IRR]); beta = np.array([b * scale for _, b in IRR])
    ep = epochs(int(gamma * d))
    if uncoupled:
        ep = [(a, b, 1, 1 if a > 0 else 0) for a, b, _, _ in ep]
    E = np.array(ep, dtype=np.float64)
    x = np.ones((3, N)); H = np.zeros((3, N))
    it, tot, dmax, ok = iterate(x, float(d), pi, beta, E[:, 0], E[:, 1], E[:, 2].astype(np.int64),
                                E[:, 3].astype(np.int64), GL_X, GL_W, 1 if uncoupled else 3, maxit, 0.5, H)
    return ok, it, tot, max(e[2] for e in ep)


def threshold(d, N, lo, hi, tol=2e-4, scale=0.9):
    log = []
    while hi - lo > tol:
        g = 0.5 * (lo + hi)
        t0 = time.time()
        ok, it, tot, Lmax = run(d, g, N, scale)
        log.append((g, ok, it, tot, round(time.time() - t0, 1)))
        print(f"  d={d:.3g} gamma={g:.5f} ok={ok} it={it} unresolved={tot:.3g} Lmax={Lmax} {time.time()-t0:.1f}s", flush=True)
        if ok == 1:
            hi = g
        else:
            lo = g
    return lo, hi


if __name__ == '__main__':
    N = int(sys.argv[2]) if len(sys.argv) > 2 else 4096
    lo0 = float(sys.argv[3]) if len(sys.argv) > 3 else 1.0
    hi0 = float(sys.argv[4]) if len(sys.argv) > 4 else 1.10
    tol = float(sys.argv[5]) if len(sys.argv) > 5 else 2e-4
    for d in [float(v) for v in sys.argv[1].split(',')]:
        lo, hi = threshold(d, N, lo0, hi0, tol)
        print(f"RESULT d={d:.4g} N={N} gamma_DE in ({lo:.5f}, {hi:.5f}]", flush=True)
