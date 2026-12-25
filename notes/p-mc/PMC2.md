# P-MC-2: quadratic-variety dispersers and multiplicative complexity (2026-12-24)

Model: XOR-AND circuits over F_2, C_∧(f) = number of AND gates. Each AND input is an affine
function of x plus an XOR of earlier AND outputs.

Definition (Golovnev–Kulikov, ITCS'16 / ECCC TR15-170; Golovnev's NYU thesis, Def. 3/4):
an (n, t)-quadratic variety is the common zero set of ≤ t polynomials of degree ≤ 2; f is an
(n, t, s)-quadratic disperser if f is non-constant on every (n, t)-quadratic variety of size ≥ s.
Random f are (n, t, s)-quadratic dispersers when t = o(s / n²) (thesis, Lemma 1). No explicit
quadratic disperser in NP is known (thesis, Ch. 1).

## Claim (2-for-1 elimination)
If f is an (n, t, s)-quadratic disperser with t ≥ n − log₂ s + 1, then
C_∧(f) ≥ 2(n − log₂ s) − 1.
In particular an explicit (n, n, n^{O(1)})-quadratic disperser would give C_∧ ≥ 2n − O(log n)
(random functions are (n, n, n^{3+ε}) dispersers).

## Proof
Keep a variety S (current equations) on which the circuit computes f, |S| ≥ 2^{n−j} after j
equations, and rewrite the circuit so that eliminated gates are XORs of remaining gates and
affine functions (valid on S). One step removes two AND gates with one equation of degree ≤ 2:

* Case 1: some AND gate G = L·R has an input, say L = A + Q, where A is affine and Q is a
  nonempty XOR of *bottom* gates (gates with affine inputs; each is a product of two affine
  forms, so L has degree ≤ 2). Such a G exists whenever some gate reads another gate: take a
  gate of AND-depth 2. Impose L = c, with c ∈ {0,1} the value taken on at least half of S. On the
  new S, G = c·R needs no AND gate, and one bottom gate G' in Q satisfies
  G' = c + A + (Q − G'), so it is an XOR of the others and an affine function. Two gates gone.
* Case 2: no gate reads another (AND-depth 1). Then f = affine + Σ G_i over the gates used
  (single output; unused gates are deleted). Impose G_1 + G_2 = c (degree 2, majority value c);
  then f = affine + c + Σ_{i≥3} G_i. Two gates gone. A last single gate A·B: impose A = c
  (affine).
If L (resp. G_1+G_2) is constant on S, no halving is needed.
After j = ⌈C/2⌉ equations f is affine on S, |S| ≥ 2^{n−j}; one more equation (f = majority
value) makes f constant on a variety of size ≥ 2^{n−j−1} defined by j + 1 ≤ t polynomials of
degree ≤ 2. The disperser property forces 2^{n−j−1} < s, i.e. ⌈C/2⌉ ≥ n − log₂ s, so
C ≥ 2(n − log₂ s) − 1. ∎

Checked points: the equation polynomials have degree ≤ 2 in x at the time they are imposed
(only bottom gates appear in L); the rewritten circuit stays an XOR-AND circuit; halving by
majority value keeps |S| ≥ 2^{n−j} without any rank argument (the obstacle GK point out for
quadratic varieties, size not determined by the number of equations, is avoided this way).

## Prior art (Regel #1)
* arXiv:2612.22834v1 (Braulov et al.): full text read; no mention of quadratic varieties,
  quadratic dispersers, or any conditional 2n bound for C_∧.
* Golovnev's thesis (contains GK16 as Ch. 5): text extracted; the word "multiplicative" does not
  occur; GK16 is about general (B2 / De Morgan) circuits, 3.11n.
* ECCC TR15-170 itself could not be read (ECCC down, 503, 2026-12-23/24). Status: implication
  not found in the literature checked; folklore status unknown — the argument is short, so a
  specialist may know it.

## 2b: lifting beyond 2n
(i) 3-for-1: one quadratic equation L = c removes G and one gate of Q. With c = 0 the gate G
becomes 0, but its readers only lose an input, they are not removed. No general third
elimination; circuits where every depth-2 gate has |Q| = 1 and the bottom gates feed different
gates give exactly 2 per equation. Not pursued further.

(ii) Combination with the top collision T(a) = T(b) of 2612.22834: the final step needs
D_h f constant on V, h = a − b, so V must satisfy x ∈ V ⇒ x + h ∈ V and T must be affine there.
For a quadratic equation E = c this requires E(x + h) = E(x) on V, i.e. the extra *affine*
equation D_h E = const (D_h E has degree ≤ 1). That costs a second halving per quadratic
equation: 2 equations for 2 gates, the same rate as the affine Lemma 3.4. Unless D_h E happens
to be constant on V, the hybrid gives nothing over (3/2)n. The "bad case" L* = Q + A,
R* = Q + B (same Q) is the case where the line A = B through both value pairs has an affine
equation; it only shows that pair-preserving quadratic steps are sometimes impossible, the
h-invariance cost above applies in every case.

Verdict P-MC-2: implication "quadratic disperser ⇒ C_∧ ≥ 2(n − log s) − 1" holds (short proof,
apparently not in the checked literature), but it stops at 2n, is conditional on an object
nobody can construct, and does not combine with the collision argument. Gate: no GO (> 2n
not reached); worth a remark in a paper, not a branch.
