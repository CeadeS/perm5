# Stück 5 (P-SF): spectral flats → Boolean circuits (2026-12-25)

Sources read: arXiv:2612.00720v7 (T. S. Tomar, 161 pp., 23 Dec 2026; actual title "Lower bounds
for inner product and Kronecker powers: composite moduli, threshold gates, and linear circuits of
every depth"); arXiv:2612.29936v2 (Z. Zhu, J. Ren); arXiv:2612.31954 (Aravind, Dewan, Gupta,
Saha). HTML read verbatim up to Sec. 3.7 (00720), through Sec. 8 (29936); rest by summary.
The Lean archive of 2612.00720 (lean.tar.gz) was unpacked and the Theorem-M files read.

## (a) Mechanism
* "Spectral flat" (00720, Dependencies paragraph): a Euclidean plane of compatible spectral prices
  in which every binary wire costs its length; imported from the unrefereed OpenAI preprint [86]
  ("Euclidean geometry in the asymptotic spectrum of tensors"). It is used for linear
  circuits (Theorems A, B, C, E) and — **correction, see the addendum below** — also for Boolean
  functions in Section 6 (Theorem D), through the communication matrix.
* The Boolean depth-two result, **Theorem M** (IP_q against MOD_m ∘ SYM_w, composite m,
  s+1 ≥ exp(εk/D)), uses **no spectral flats** (the paper says Thm M uses none of [86]/[89]).
  It is a polynomial method:
  1. Lucas digits + CRT (Lemmas 3.7–3.9): for each p^e ∥ m a multilinear P ∈ F_p[g] of degree
     ≤ p^e − 1 in the gate outputs with P = [Σ a_j g_j ≢ 0 mod p^e] on {0,1}^s. Booleanity
     enters only here: powers g^ℓ → g (exact on {0,1}^s), so x_i² = x_i is never an issue; the
     bottom gates are not arithmetized at all (G arbitrary).
  2. Lemma 3.10: a product of ≤ D gates G(⟨u,x⟩, y) depends on x only through block counts on the
     common refinement of weight patterns, ≤ c = (2w+1)^D blocks ("Young sums").
  3. One-sided lemma (Thm 3.14): a Young sum with ≤ e^{ε₀k} pieces (ε₀ = 1/(C₀c⁸q)) vanishing on
     {u : |u∩Y| ≡ r mod q} vanishes at generic points (Hoeffding balance), needs p ∤ q.
  4. Counting: the covers are rarely nonzero, but [Σ a_j g_j ≢ 0 mod m] has density ≥ 1/4^{q−1}.
* 2612.29936: formal arithmetic circuits over any field, cut-rank of the coefficient tensor of the
  set-multilinear projection, three-part / disjoint-block decompositions, Gaussian medians to
  recover exactly r letters; imports the same Euclidean price theory ([6,7]). No Boolean claim.
* 2612.31954: NW-NONZERO (is NW_{q,k}(a) ≠ 0 over Z for a ∈ {0,1}^{q²}) is NP-complete under
  Las-Vegas reductions; NW is VNP-complete. Its circuit consequences are conditional on the
  unrefereed super-polynomial claims of Anthropic/OpenAI preprints.

## (b) Extension test
**Small side result (subsumed, see addendum): Theorem M for gates reading t linear forms.** In the proof, the bottom gates
enter only through Lemma 3.10 (checked in the paper and in the Lean code: `young_struct` /
`cover` in `Proofs/M/Covering.lean`; `M_thm_of_osl` uses nothing else about the gates). Replacing
G(⟨u,x⟩, y) by G(⟨u₁,x⟩, …, ⟨u_t,x⟩, y) only changes the block bound to c = (2w+1)^{tD}. Hence

  MOD_m ∘ G_t circuits computing IP_q (gcd(m,q) = 1) need s + 1 ≥ exp(k / (C₀ (2w+1)^{8tD} q D)).

This covers depth-three circuits MOD_m ∘ ANY_t ∘ SYM_w (middle gates of fan-in t over bounded-weight
SYM/threshold/MOD_{m'} gates, arbitrary in y): 2^{Ω(k)} for fixed t, 2^{k^{1−δ}} for
t ≤ δ log k / (8D log(2w+1)), trivial beyond t ≈ log k. Lean: `lean/MultiForm.lean`, checked on top of the
paper's Lean archive: `M_multi_holds` builds, axioms propext/Classical.choice/Quot.sound only
(Lean kernel; see `lean/README.md`). Novelty: not stated in the paper; it is a direct corollary of its proof. Not checked against
the CC⁰ depth-3 literature (e.g. MOD_m ∘ MOD_r ∘ AND_d bounds), so it may be known in other words.

**Negative:**
* Unbounded middle fan-in (true depth 3, AC⁰[m]∘…): the c⁸ in ε₀ kills the bound once
  t ≳ log k (block count c^t). This is the "too many local tables" wall.
* AND bottom gates in the mixed-core case: equivalent to linear weak-degree lower bounds for
  MOD_q modulo a non-prime-power m (Tardos–Barrington's open problem; best known Ω(log n)),
  stated in the paper (Sec. 3.1).
* MOD_2 for IP_2: impossible, IP_q ∈ MOD_q ∘ AND_2 with k gates, so gcd(m,q) = 1 is necessary.
* Valiant's depth-3 / rigidity route: the depth-two wire measure Σ√(nnz U_i nnz V_i) + nnz Z
  of Theorem A is ≤ r·N for Valiant's decompositions (rank r = N/log log N, dense factors), far
  above N^{1.207}; no contradiction, the measure is blind to the rigidity regime.
* Spectral flats themselves are wire prices of linear circuits; there is no Boolean gate whose
  cost they bound (an AND/OR of two bits has no "length" in the price geometry).

## (c) Falsification: where the transfer to Boolean circuits breaks
* 2612.29936 → Boolean: the measure is a function of the *formal* polynomial (cut-ranks of the
  set-multilinear projection). A Boolean circuit only yields P with P ≡ NW on {0,1}^N, i.e.
  P − NW ∈ (x_i² − x_i). Non-multilinear monomials of P (x_{1a}² x_{2b} …) collapse onto
  set-multilinear monomials under multilinearization, so the set-multilinear part of
  multilin(P) is not controlled by the projection argument; multilinearizing a small circuit can
  blow up exponentially. And by 2612.31954 the Boolean function NW-NONZERO is NP-complete, so a
  Boolean super-polynomial bound for it would be NP ⊄ P/poly: no cheap transfer can exist.
* 3-XOR-SAT cancellation: not relevant here; the NP-hardness reduction goes through 3-CSP/3-SAT.

## Gate
PRUNE of the main route (spectral flats → Boolean): barrier S64 = "formal-to-Boolean collapse"
(the tensor/price measures are invariants of formal polynomials or of linear wires, not of
functions on {0,1}^n; the only Boolean result, Theorem M, is a polynomial method whose block count
explodes at middle fan-in ≈ log k, and whose AND case is the Tardos–Barrington weak-degree
problem). Side result: the t-form extension of Theorem M (small, Lean-checkable).


## Addendum (2026-12-25): Section 6, Section 10, Sections 3.8–3.9 read verbatim
Read from the v7 PDF (text extracted locally; the HTML route was truncated at Lemma 3.26).

### The Boolean spectral-flat channel (Section 6)
Chain (Lemmas 6.3–6.7, Prop. 6.1, Thm 6.8/6.10/6.12):
1. Exact algebraic top: f = c₀ + Σ c_j g_j (SUM), or f = P(g₁,…,g_s) with deg P ≤ D over a field
   (MOD_{p^r}: D = p^r − 1 by Lucas; CC⁰[p] of depth Δ: D = (p−1)^Δ). Multilinearization only in
   the gate outputs: M_f = λ₀J + Σ_{|I|≤D} λ_I M_{g_I}, g_I = ∧_{j∈I} g_j, ≤ (s+1)^D terms.
2. Every threshold gate has a communication matrix with a rectangle partition of multiplicity
   μ ≤ k + 2 (binary-digit staircase, Lemma 6.3(b)); exact threshold μ ≤ 1; μ is
   multiplicative under ∧. A matrix D T D' with μ(T) ≤ m has depth-two cost ≤ mN.
3. Hence cost(λJ + λ'M_f) ≤ N((s+1)(k+2))^D, while H_k = J − 2M_{IP⊕} = A^{⊗k} and
   R_k = J − M_BIP have cost ≥ N^{1+β} resp. wires ≥ N^{1+γ−o(1)} (planar spectral point [86]).
   Boolean inputs never need x_i² = x_i: they only index the matrix; the identities hold
   entrywise over Z, hence over every field.

Where the channel tears (paper's own Section 6.7 "What the method does not reach", our
formulation):
* (T1) **THR top.** The channel needs an *exact* low-degree identity f = P(g). A threshold top
  only fixes a sign pattern. BIP = OR of k ANDs is one THR gate over k THR gates, so a THR top is
  exponentially stronger than SUM/MOD_p, and THR∘THR is out of reach (for IP⊕ only
  2^{Ω(k^{1/12})} is known, by rigidity [14]).
* (T2) **Depth 3 / a middle threshold layer.** The per-gate measure is bounded only for gates
  with μ = poly(k). A single THR∘THR gate already saturates it: M_BIP = J − R_k has depth-two
  wire cost ≥ N^{1+γ−o(1)} = N·2^{γk−o(k)} although BIP is a THR∘THR circuit with k + 1 gates.
  So no bound "cost(M_g) ≤ N·poly(k)" holds for middle gates of type THR∘THR, and
  SUM∘THR∘THR / MOD_p∘THR∘THR fall outside the channel by a factor 2^{γk}. ANDs of t
  thresholds stay inside (μ ≤ (k+2)^t), which is why polynomial tops of bounded degree work.
* (T3) **Composite moduli.** MOD_6 is not a low-degree polynomial over any field (Lemma 6.5 fails);
  only Section 6.6 (disjointness, special accepting sets, via Williams' support bound) and
  Section 7 (stretched-exponential, Williams' rigidity method) reach MOD_m∘THR.
* (T4) **ETHR∘ETHR.** One gets a combination of few equality matrices whose zero pattern is
  prescribed but whose nonzero entries are free; a bound would have to hold for every matrix with
  that support, whereas the spectral bounds concern specific matrices (R_k, H_k).
* (T5) **Characteristic 2 for IP⊕:** H_k = J degenerates; IP⊕ ∈ MOD₂∘THR with k gates.

**Barrier S64 (replaces the formulation above): "exact-identity / saturated-measure wall" of the
communication-matrix channel.** The spectral-flat route to Boolean lower bounds needs (i) an exact
low-degree algebraic identity at the top and (ii) a bottom class whose communication matrices
have rectangle partitions of polynomial multiplicity. A THR top violates (i), MOD_6 violates (i),
and a middle THR∘THR layer violates (ii) because the hard matrix R_k itself is (up to J) the
matrix of a size-(k+1) THR∘THR circuit. The Zhu–Ren formal-polynomial route is a separate,
older wall (labelled S37b in the outside plan; not re-derived here).

### Section 10 (open problems), Boolean/threshold front
* Replace the planar point [86] by a classical spectral point (would make Theorem D
  independent of the unrefereed preprint): research on tensor spectra, not our toolset.
* THR∘THR for IP⊕: 2^{Ω(k)} open (2^{Ω(k^{1/12})} known) — sign-rank/rigidity, hard.
* Exponential bounds for MOD₆∘THR (q coprime to 6) open; superlinear bounds for MOD₆∘THR with
  accepting set {0} for q = 2^a3^b ∉ {2,3,6} open (polynomial size suffices) — would be a new
  superlinear ACC∘THR-type bound with arbitrary weights; no handle.
* MOD₂∘THR for IP_q with ramp/flat gate families: N ≥ p^{1.5+ε} / k^{1.5+ε} (Section 8) — very
  specialized structural questions (sparse products of operators D_sE_s; rigidity of sums of
  staircases).
* Theorem M for non-product accepting sets; mixed core = Tardos–Barrington weak degree.
Verdict: no realistic attack point for us; ticked off.

### M_multi_holds vs Sections 3.8–3.9
Corollary 3.34(1) (Section 3.9) covers bottom gates G(x∩H, ⟨u,x⟩, y) whose x-weights take at most
c₀ distinct real values, with c = c₀^D. A gate G(⟨u₁,x⟩, …, ⟨u_t,x⟩, y) with u_l ∈ {−w..w}^k is
such a gate: put u = Σ_l (2wk+1)^l u_l; then ⟨u,x⟩ determines every ⟨u_l,x⟩ (base-(2wk+1)
digits, |⟨u_l,x⟩| ≤ wk) and u takes at most (2w+1)^t distinct values. So c₀ = (2w+1)^t,
c = (2w+1)^{tD}: **exactly the bound of M_multi_holds, and Cor. 3.34 with the sharper
one-sided lemma (Thm 3.31, c⁶ instead of c⁸) is stronger.** Cor. 3.34 is formalized in the
paper's archive (`Mw_cor_distinct_holds`, Proofs/V4/MwHead7.lean). Our `lean/MultiForm.lean`
is therefore only an independent re-check of a special case; no further work on it.
