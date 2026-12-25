# P-MC-1: is (3/2)n a barrier for directional dispersers? (2026-12-24)

Definition (2612.22834v1, Sec. 2): f is a k-directional affine disperser if for every affine V
with dim V ≥ k and every h ≠ 0 in V − V, D_h f is non-constant on V.
Since D_h f is h-invariant, a maximal affine subspace on which D_h f is constant contains the
direction h, so

  k*(f) := min{k : f is k-directional} = 1 + max_{h≠0} K(D_h f),

K(g) = largest dimension of an affine subspace on which g is constant. Theorem 1.1 says
C_∧(f) ≥ (3/2)n − k*(f), i.e. k*(f) ≥ (3/2)n − C_∧(f).

A barrier S64 would be: explicit f with C_∧(f) ≤ (3/2)n + o(n) and k*(f) = o(n) (ideally
O(log n)).

## Computation (`dirdisp.py`, exact DFS, validated against brute force for n = 4, 5)
Logs: `exact.log`, `sweep8.log`. IP = inner product on n bits (n/2 AND gates).

| f | AND gates | n=6 | n=8 |
|---|---|---|---|
| IP | n/2 | 6 | 8 |
| IP∘T_seq, y_i = x_i + y_{i−1}y_{i−2} | 3n/2 − 2 | 5 | 7 |
| IP∘Feistel, 2 rounds | 3n/2 | 6 | 8 |
| IP∘Feistel, 3 rounds | 2n | 6 | 8 |
| IP∘random permutation | exponential | 5 | 6 |
| random f | exponential | 5 | 6 |

n = 10 (exact) was stopped after IP (k* = 10): one function took > 1 h; not needed for the
verdict.

Random XOR-AND circuits, n = 8, 3 samples each (`sweep8.log`):

| AND gates s | k* | lower bound (3/2)n − s from Thm 1.1 |
|---|---|---|
| n | 7, 7, 7 | 4 |
| 5n/4 | 6, 6, 6 | 2 |
| 3n/2 | 6, 6, 6 | 0 |
| 2n | 6, 6, 6 | 0 |
| 3n | 6, 6, 6 | 0 |
| random function | 6, 6, 6 | – |

Already with s = 5n/4 random circuits reach the random-function value 6 at n = 8; asymptotically
Theorem 1.1 forces k* ≥ n/4 for s = 5n/4, so this only shows that n = 8 is far too small.

## Analytic attack on the proposed candidates
* IP∘T_seq: on V = {x_0 = x_2 = x_4 = … = 0} (dim n/2) one gets y_even = 0, y_odd = x_odd, so
  T is linear on V and f = IP∘T is quadratic there; D_h f is affine on V and constant on a
  subspace of dimension ≥ n/2 − 1 containing h. Hence k*(IP∘T_seq) ≥ n/2. Not a disperser.
* General principle: if S is quadratic (IP, n/2 gates) and T is affine on a subspace of
  dimension d, then k*(S∘T) ≥ d. A barrier of the form "quadratic S ∘ cheap T" needs a map T
  with ≈ n AND gates that is affine on no subspace of dimension ω(log n). Lemma 3.4 only
  guarantees affine subspaces of dimension n − C_∧(T) ≥ 0, so this is not ruled out, but the
  natural cheap T (sequential, few-round Feistel) all have large affine subspaces
  (two gates die per linear equation, as for T_seq).
* Feistel with 2 or 3 rounds: k* = n at n = 6, 8, i.e. some D_h f is affine on a hyperplane —
  worse than T_seq.

## Small-n caveat
For n ≤ 10, log₂ n ≈ 3 and a random function already has k* ≈ n − 2; the exact numbers cannot
separate O(log n) from Θ(n). They are useful only to falsify candidates (k* = n or near n), not
to confirm a barrier.

Verdict P-MC-1: no S64 construction found; the suggested candidates are provably not o(n)-
directional dispersers (k* ≥ n/2 for T_seq; numerically k* = n for Feistel). Whether some
f with C_∧ ≈ (3/2)n is an o(n)-directional disperser stays open; the natural route needs a
"linearization-resistant" T with ≈ n AND gates, which we do not have.
