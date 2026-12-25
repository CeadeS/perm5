# P-MC-3: multi-output beyond (5/2)n (2026-12-24)

Corollary 1.2 of arXiv:2612.22834v1 (read in full): F(x) = (x_1 f(x), …, x_n f(x)), optimal
circuit with gates g_1..g_s in reverse topological order. λ·F(x) = ⟨λ,x⟩ f(x). Choose λ ≠ 0
with Σ_i λ_i c_ij = 0 for the top n − 1 gates (n − 1 equations, n unknowns); these gates then
drop out of λ·F, so C_∧(λ·F) ≤ s − n + 1. On the hyperplane ⟨λ,x⟩ = 1, λ·F = f is a
k-directional disperser in n − 1 variables, so s − n + 1 ≥ (3/2)(n − 1) − k.

## Observation 1: for this F the bound is tight relative to f
C_∧(F) ≤ C_∧(f) + n (compute f, then the n products x_i·f). Hence any bound
C_∧(F) ≥ (5/2)n + c implies C_∧(f) ≥ (3/2)n + c. For this F, beating (5/2)n − O(log n) is at
least as hard as beating (3/2)n − O(log n) for the single-output f (P-MC-1). It is not an
independent lever.

## Observation 2: the two arguments use disjoint gates
Output elimination removes the top n − 1 gates; the collision argument then needs 2r ≥ n for
the top r gates of what remains, below the removed ones. The collision pair (a, b) must satisfy
T(a) = T(b) for the inputs of all remaining top gates; the removed gates are not part of T, and
including them only enlarges T (2r' ≥ 2(n − 1 + r)), which makes the collision harder, not
easier. Choosing λ after (a, b) does not help: λ has exactly n − 1 constraints already and no
slack. Taking the fibre T^{-1}(y) before elimination gives nothing either, since the eliminated
gates are exactly those not read by T.

## Observation 3: other F
For m outputs with every nonzero combination λ·F a k-directional disperser on the whole space,
the same argument gives (m − 1) + (3/2)n − k; for m = n this is (5/2)n − k − 1, the same
constant. A bound > (5/2)n for F: F_2^n → F_2^n with this method requires a single-output bound
> (3/2)n.

Verdict P-MC-3: PRUNE. Multi-output beyond (5/2)n reduces to single-output beyond (3/2)n.
