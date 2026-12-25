"""Sanity check: Future-width estimator algorithm for UNPRED^OP.

Order pi = identity.  Predictor j at index i_j reads all bits before i_j
plus a set Fut_j of at most w bits after i_j (w = future-read width).
Pessimistic estimator over k independent strings, bits fixed one at a time;
conditional success probability q = 1/2 while s_i is unset, otherwise exact
average over the unset bits in Fut_j (2^w oracle calls).  Checks that the
output multiset has advantage < eps for every predictor.
"""
import itertools, math, random, sys

def make_instance(n, m, w, rng):
    preds = []
    for _ in range(m):
        i = rng.randrange(n)
        later = list(range(i + 1, n))
        fut = rng.sample(later, min(w, len(later)))
        reads = list(range(i)) + sorted(fut)
        table = {}
        def P(s, reads=reads, table=table):
            key = tuple(s[u] for u in reads)
            if key not in table:
                table[key] = rng.randrange(2)
            return table[key]
        preds.append((i, sorted(fut), P))
    return preds

def q_success(pred, s):
    i, fut, P = pred
    if s[i] is None:
        return 0.5
    free = [u for u in fut if s[u] is None]
    tot = 0
    for bits in itertools.product((0, 1), repeat=len(free)):
        t = list(s)
        for u, b in zip(free, bits):
            t[u] = b
        tot += (P(t) == t[i])
    return tot / (1 << len(free))

def solve(n, preds, eps):
    m = len(preds)
    k = math.floor(math.log(2 * m) / (2 * eps * eps)) + 1
    lam = math.log((0.5 + eps) / (0.5 - eps))
    c = math.exp(lam) - 1
    S = [[None] * n for _ in range(k)]
    fac = [[1 + c * 0.5 for _ in range(k)] for _ in range(m)]
    def phi():
        return sum(math.prod(fac[j]) for j in range(m))
    for pos in range(n):
        for t in range(k):
            best = None
            for b in (0, 1):
                S[t][pos] = b
                new = [1 + c * q_success(preds[j], S[t]) for j in range(m)]
                old = [fac[j][t] for j in range(m)]
                for j in range(m):
                    fac[j][t] = new[j]
                val = phi()
                for j in range(m):
                    fac[j][t] = old[j]
                if best is None or val < best[0]:
                    best = (val, b, new)
            S[t][pos] = best[1]
            for j in range(m):
                fac[j][t] = best[2][j]
    final = phi() * math.exp(-lam * (0.5 + eps) * k)
    return S, k, final

def max_adv(S, preds):
    worst = 0.0
    for i, fut, P in preds:
        succ = sum(P(s) == s[i] for s in S) / len(S)
        worst = max(worst, succ - 0.5)
    return worst

if __name__ == "__main__":
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    eps = 0.2
    fails = 0
    for trial in range(30):
        n = rng.randrange(6, 13)
        m = rng.randrange(4, 25)
        w = rng.randrange(0, 4)
        preds = make_instance(n, m, w, rng)
        S, k, final = solve(n, preds, eps)
        adv = max_adv(S, preds)
        ok = adv < eps
        fails += not ok
        print(f"n={n:2d} m={m:2d} w={w} k={k:3d} Phi_end={final:.3f} max_adv={adv:.3f} {'ok' if ok else 'FAIL'}")
    print("failures:", fails)
