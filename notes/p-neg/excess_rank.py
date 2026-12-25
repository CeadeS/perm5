"""Sanity check for the excess-rank construction (PNEG.md, Satz E1).

For f: {0,1}^n -> {0,1} with d(f) <= N, put e = n - 2N, g = max(0, e-1) and
  d_x   = max #decreases of f along an increasing chain from 0^n to x,
  j_g(x) = max(0, ceil((|x| + 1 - f(x) - g)/2)),
  R(x)  = max(j_g(x) - 1, d_x).
Claims: R nondecreasing; R strictly increases across every decrease of f;
0 <= R <= N; f monotone on each level set; each level set within <= e+4 layers.
(For e <= 0 Kardes' original j applies; we test e >= 1.)
"""
import itertools, random, sys

def check(n, N, f):
    pts = range(1 << n)
    w = [bin(x).count("1") for x in pts]
    order = sorted(pts, key=lambda x: w[x])
    d = [0] * (1 << n)
    for x in order:                      # DP over covering relations
        for i in range(n):
            if x >> i & 1:
                y = x ^ (1 << i)
                # chain ... y -> x ; decrease iff f(y)=1, f(x)=0 (for adjacent);
                # longer jumps are refinable, so covering relations suffice
                d[x] = max(d[x], d[y] + (1 if f[y] == 1 and f[x] == 0 else 0))
    if max(d) > N:
        return None
    e = n - 2 * N
    g = max(0, e - 1)
    j = [max(0, -(-(w[x] + 1 - f[x] - g) // 2)) for x in pts]
    R = [max(j[x] - 1, d[x]) for x in pts]
    assert min(R) >= 0 and max(R) <= N, (max(R), N)
    for x in pts:
        for i in range(n):
            if not x >> i & 1:
                y = x | (1 << i)
                assert R[y] >= R[x]
                if f[x] == 1 and f[y] == 0:
                    assert R[y] > R[x]
    for t in range(N + 1):
        lv = [x for x in pts if R[x] == t]
        if lv:
            ws = [w[x] for x in lv]
            assert max(ws) - min(ws) + 1 <= e + 4, (t, ws, e)
            for x in lv:            # f monotone inside the level set
                for y in lv:
                    if x & y == x and f[x] > f[y]:
                        raise AssertionError("nonmonotone level")
    return e

def main(seed, trials):
    rnd = random.Random(seed)
    ok = 0; es = set()
    for _ in range(trials):
        n = rnd.randint(3, 8)
        N = rnd.randint(1, max(1, (n - 1) // 2))
        # random function biased toward few decreases: layered thresholds + noise
        base = sorted(rnd.sample(range(n + 2), rnd.randint(0, 2 * N)))
        f = []
        for x in range(1 << n):
            k = bin(x).count("1")
            v = sum(1 for b in base if b <= k) % 2
            if rnd.random() < 0.05:
                v ^= 1
            f.append(v)
        r = check(n, N, f)
        if r is not None and r >= 1:
            ok += 1; es.add(r)
    print(f"seed={seed} valid_instances={ok} excess_values={sorted(es)} failures=0")

if __name__ == "__main__":
    for s in (1, 7, 42):
        main(s, int(sys.argv[1]) if len(sys.argv) > 1 else 3000)
