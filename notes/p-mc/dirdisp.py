"""P-MC-1: directional-disperser parameter of small candidate functions.

For f: F_2^n -> F_2 let K(g) be the largest dimension of an affine subspace on which g is
constant.  D_h f is h-invariant, so a maximal constant subspace of D_h f contains the
direction h, and

    f is a k-directional affine disperser  <=>  max_{h != 0} K(D_h f) < k,

so kstar(f) = max_h K(D_h f) + 1 is the smallest k for which f is one.

Exact search (DFS over subspaces inside the level set, pruned by |X_S| >= 2^(best+1)) for small
n; for larger n the search is run on sampled (h, a) and gives a lower bound on kstar.
Usage: python dirdisp.py n [samples_h] [samples_a]
"""
import sys, time
import numpy as np
from numba import njit


@njit(cache=True)
def dfs(X0, best, N, n):
    # iterative DFS over subspaces S (basis vectors increasing); Xs[d] = {u : a+S_d+u in level set}
    Xs = np.zeros((n + 2, N), np.uint8)
    cnt = np.zeros(n + 2, np.int64)
    nxt = np.zeros(n + 2, np.int64)
    Ss = np.zeros((n + 2, N), np.uint8)   # Ss[d, u] = 1 iff u in S_d
    Ss[0, 0] = 1
    Xs[0, :] = X0
    cnt[0] = X0.sum()
    if cnt[0] < (1 << (best + 1)):
        return best
    nxt[0] = 1
    d = 0
    while d >= 0:
        if d > best:
            best = d
        if cnt[d] < (1 << (best + 1)) or nxt[d] >= N:
            d -= 1
            continue
        v = nxt[d]
        nxt[d] = v + 1
        if Xs[d, v] == 0 or Ss[d, v] == 1:
            continue
        c = 0
        for u in range(N):
            y = Xs[d, u] & Xs[d, u ^ v]
            Xs[d + 1, u] = y
            c += y
        if c >= (1 << (best + 1)):
            cnt[d + 1] = c
            nxt[d + 1] = v + 1
            for u in range(N):
                Ss[d + 1, u] = Ss[d, u] | Ss[d, u ^ v]
            d += 1
    return best


@njit(cache=True)
def maxconst(g, best, N, n, a_list):
    # largest affine subspace on which g is constant, over base points a in a_list
    X = np.empty(N, np.uint8)
    for a in a_list:
        c = g[a]
        for u in range(N):
            X[u] = 1 if g[a ^ u] == c else 0
        best = dfs(X, best, N, n)
    return best


def kstar(f, n, hs=None, as_=None, rng=None):
    N = 1 << n
    best = 0
    hs = range(1, N) if hs is None else hs
    for h in hs:
        g = (f ^ f[np.arange(N) ^ h]).astype(np.uint8)
        a_list = np.arange(N) if as_ is None else rng.choice(N, as_, replace=False)
        best = maxconst(g, best, N, n, a_list.astype(np.int64))
    return best + 1


def bits(x, n):
    return [(x >> i) & 1 for i in range(n)]


def tt(fun, n):
    return np.array([fun(bits(x, n)) for x in range(1 << n)], np.uint8)


def ip(y):
    m = len(y) // 2
    return sum(y[i] & y[m + i] for i in range(m)) & 1


def T_seq(x):
    y = list(x)
    for i in range(2, len(x)):
        y[i] = x[i] ^ (y[i - 1] & y[i - 2])
    return y


def T_feistel(x, rounds=2):
    m = len(x) // 2
    L, R = list(x[:m]), list(x[m:])
    for _ in range(rounds):
        F = [R[i] & R[(i + 1) % m] for i in range(m)]
        L, R = R, [L[i] ^ F[i] for i in range(m)]
    return L + R


def candidates(n, rng):
    perm = rng.permutation(1 << n)
    ip_tt = tt(ip, n)
    return {
        "IP (quadratic, n/2 AND)": ip_tt,
        "IP∘T_seq (3n/2-2 AND)": tt(lambda x: ip(T_seq(x)), n),
        "IP∘Feistel2 (3n/2 AND)": tt(lambda x: ip(T_feistel(x, 2)), n),
        "IP∘Feistel3 (2n AND)": tt(lambda x: ip(T_feistel(x, 3)), n),
        "IP∘random perm": ip_tt[perm],
        "random f": rng.integers(0, 2, 1 << n).astype(np.uint8),
    }


if __name__ == "__main__":
    n = int(sys.argv[1])
    sh = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    sa = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    rng = np.random.default_rng(1)
    for name, f in candidates(n, rng).items():
        t = time.time()
        if sh:
            hs = rng.choice(np.arange(1, 1 << n), sh, replace=False)
            k = kstar(f, n, hs, sa or None, rng)
            tag = f"lower bound (h={sh}, a={sa or 'all'})"
        else:
            k = kstar(f, n)
            tag = "exact"
        print(f"n={n} {name:28s} kstar={'>=' if sh else '='}{k}  [{tag}] {time.time()-t:.1f}s",
              flush=True)


def random_circuit_tt(n, s, rng, out_dense=True):
    """Truth table of a random XOR-AND circuit with s AND gates: each AND input is a random
    affine function of x plus a random XOR of earlier gate outputs (each earlier gate with
    prob. 1/2); the output is a random affine function plus a random XOR of the gates, always
    including the last gate."""
    N = 1 << n
    X = np.array([[(x >> i) & 1 for i in range(n)] for x in range(N)], np.uint8)
    G = np.zeros((N, s), np.uint8)
    for j in range(s):
        ins = []
        for _ in range(2):
            w = rng.integers(0, 2, n).astype(np.uint8)
            v = (X @ w + rng.integers(0, 2)) & 1
            if j:
                pw = rng.integers(0, 2, j).astype(np.uint8)
                v = (v + G[:, :j] @ pw) & 1
            ins.append(v.astype(np.uint8))
        G[:, j] = ins[0] & ins[1]
    w = rng.integers(0, 2, n).astype(np.uint8)
    pw = rng.integers(0, 2, s).astype(np.uint8)
    pw[-1] = 1
    return ((X @ w + G @ pw) & 1).astype(np.uint8)


def sweep(n, reps=3, seed=7):
    rng = np.random.default_rng(seed)
    for name, s in (("s=n", n), ("s=5n/4", 5 * n // 4), ("s=3n/2", 3 * n // 2), ("s=2n", 2 * n),
                    ("s=3n", 3 * n)):
        ks = [kstar(random_circuit_tt(n, s, rng), n) for _ in range(reps)]
        print(f"n={n} random circuit {name:7s} kstar={ks}  (theorem lower bound {max(0, 3*n//2 - s)})",
              flush=True)
    ks = [kstar(rng.integers(0, 2, 1 << n).astype(np.uint8), n) for _ in range(reps)]
    print(f"n={n} random function       kstar={ks}", flush=True)
