# perm5 — Lean 4 proofs that rdc(perm₅) ≥ 20, rdc(perm₆) ≥ 23 and rdc(perm₇) ≥ 26

Complete, machine-checked proofs (Lean 4 + Mathlib, no `sorry`, no extra axioms) of:

> **Theorem.** Let `F` be an infinite field with `2 ≠ 0`, and let `n ∈ {5, 6, 7}`.
> If `A₀ ∈ Mₘ(F)` and a linear map `A₁ : Mₙ(F) → Mₘ(F)` satisfy `det (A₀ + A₁ X) = permₙ X`
> for all `X`, and `rank A₀ = m − 1` (a *regular* determinantal representation), then
> `m ≥ 20` for `n = 5`, `m ≥ 23` for `n = 6` and `m ≥ 26` for `n = 7`.

```lean
theorem Perm5.rdc_perm5_ge_20 [Field F] [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : M5 F →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hdet : ∀ X : M5 F, (A₀ + A₁ X).det = X.permanent) (hreg : A₀.rank + 1 = m) :
    20 ≤ m

theorem Perm6.rdc_perm6_ge_23 [Field F] [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : M6 F →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hdet : ∀ X : M6 F, (A₀ + A₁ X).det = X.permanent) (hreg : A₀.rank + 1 = m) :
    23 ≤ m

theorem Perm7.rdc_perm7_ge_26 [Field F] [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : M7 F →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hdet : ∀ X : M7 F, (A₀ + A₁ X).det = X.permanent) (hreg : A₀.rank + 1 = m) :
    26 ≤ m
```

`permₙ` is Mathlib's `Matrix.permanent`. Each theorem has the variants `_scaled`
(`det = c · permₙ` for any `c ≠ 0`), `'` (linear part given by coefficient matrices) and
`_complex` (`F = ℂ`). The earlier bounds are kept as corollaries
(`Perm5.rdc_perm5_ge_18`, `Perm5.rdc_perm5_ge_17`, `Perm6.rdc_perm6_ge_21`).

**Branching programs.** An algebraic branching program (`PermN.ABP`: vertices in
topological order, affine edge labels, not necessarily layered) that computes `permₙ` gives a
regular determinantal representation with one row less than the number of vertices. So the
bounds hold for branching programs without the regularity hypothesis:

```lean
theorem Perm5.abp_perm5_ge_21 [Field F] [Infinite F] (h2 : (2 : F) ≠ 0) {s : ℕ} (hs : 2 ≤ s)
    (P : ABP (M5 F) F s) (heval : ∀ X : M5 F, P.eval hs X = X.permanent) : 21 ≤ s
```

and in the same way `Perm6.abp_perm6_ge_24` and `Perm7.abp_perm7_ge_27`.

**Symmetric representations.** If `A₀` and all `A₁ X` are symmetric, the bounds double:
`Perm5.rsdc_perm5_ge_39`, `Perm6.rsdc_perm6_ge_45` and `Perm7.rsdc_perm7_ge_51` give
`m ≥ 39`, `m ≥ 45` and `m ≥ 51`, and `Chow.rsdc_chow5_ge` gives `m ≥ 8r + 1` for `F_{r,5}`.
`Chow.rsdc_chow5_le` gives a symmetric regular representation of `F_{r,5}` of size `8r + 1`,
so this bound is exact. In general a branching program with `h + 2` vertices gives a
symmetric regular representation of size `2h + 1` (`PermN.ABP.exists_regular_symm_det`).
The reason: in the symmetric normal form `c = M b` for a nonsingular symmetric matrix `M`,
and a totally isotropic subspace of the graph of `M` has at most half the dimension.

**The polynomial `F_{r,5}`.** The library `Chow` treats `F_{r,5} = ∑ᵢ xᵢ₁xᵢ₂xᵢ₃xᵢ₄xᵢ₅`
(`r` monomials of degree 5 in disjoint variables), for every `r`. Its regular determinantal
complexity over an infinite field with `2 ≠ 0` is exactly `4r + 1`:

```lean
theorem Chow.rdc_chow5_ge [Field F] [Infinite F] (h2 : (2 : F) ≠ 0) {r m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : (Fin r → Fin 5 → F) →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hdet : ∀ X, (A₀ + A₁ X).det = chow5 X) (hreg : A₀.rank + 1 = m) : 4 * r + 1 ≤ m

theorem Chow.rdc_chow5_le (F : Type*) [Field F] (r : ℕ) :
    ∃ (A₀ : Matrix (Fin (4 * r + 1)) (Fin (4 * r + 1)) F)
      (A₁ : (Fin r → Fin 5 → F) →ₗ[F] Matrix (Fin (4 * r + 1)) (Fin (4 * r + 1)) F),
      (∀ X, (A₀ + A₁ X).det = chow5 X) ∧ A₀.rank + 1 = 4 * r + 1
```

Also `Chow.abp_chow5_ge`: a branching program for `F_{r,5}` has at least `4r + 2` vertices.
The upper bound is the representation of Ju (arXiv:2612.16495, Lemma 4.5).

For large `r` the regularity hypothesis is not needed. `Chow.dc_chow5_ge` gives `m ≥ 4r + 1`
for every determinantal representation of `F_{r,5}` when `r ≥ 6`, and `Chow.sdc_chow5_ge`
gives `m ≥ 8r + 1` for every symmetric representation when `r ≥ 5` (infinite field, `2 ≠ 0`).
So `dc(F_{r,5}) = 4r + 1` for `r ≥ 6` and `sdc(F_{r,5}) = 8r + 1` for `r ≥ 5`. The proof
(`PermN/Unrestricted.lean`) uses only Krull's height theorem: if `A₀` has corank `s ≥ 2`, a
Schur complement of size `s` shows that `F_{r,5}` vanishes to order `s` at the origin, so
`s ≤ 5`, and that all partial derivatives of `F_{r,5}` lie in a prime ideal of height at most
`2s` (`2s − 1` for symmetric matrices). A prime ideal that contains these derivatives contains
two variables of each block and has height at least `2r`. The cases `3 ≤ r ≤ 5` (and
`2 ≤ r ≤ 4` for symmetric representations) need the dimension theory of determinantal
varieties and are not formalised here.

**The hafnian.** The library `Hafnian` defines the hafnian as the sum over the
perfect matchings of the complete graph on `Fin (2n)` (`Hafnian.haf`, with one variable for
each edge) and proves for `n = 7`, over an infinite field with `2 ≠ 0`:

```lean
theorem Hafnian.rdc_haf14_ge_49 [Field F] [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : (Edge 14 → F) →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hdet : ∀ X, (A₀ + A₁ X).det = haf 7 X) (hreg : A₀.rank + 1 = m) : 49 ≤ m
```

Also `Hafnian.abp_haf14_ge_50` (branching programs: at least `50` vertices) and
`Hafnian.rsdc_haf14_ge_97` (symmetric regular representations: size at least `97`). For the
orders 8, 10 and 12 the same method, with one Hessian minor of size 6 and the Erdős–Gallai
bound, gives:

| order | regular | branching programs | symmetric regular |
|---|---|---|---|
| 8 | `rdc_haf8_ge_19` | `abp_haf8_ge_20` | `rsdc_haf8_ge_37` |
| 10 | `rdc_haf10_ge_28` | `abp_haf10_ge_29` | `rsdc_haf10_ge_55` |
| 12 | `rdc_haf12_ge_38` | `abp_haf12_ge_39` | `rsdc_haf12_ge_75` |
| 14 | `rdc_haf14_ge_49` | `abp_haf14_ge_50` | `rsdc_haf14_ge_97` |

 The
proof uses the Erdős–Gallai bound for the number of edges of a graph without a matching of a
given size; it is proved here by compression (`Hafnian/Shift.lean`).

## Scope — what is and is not proved

* **Proved:** the bounds for *regular* representations (`rank A₀ = m − 1`).
* **Not formalised:** the reduction from arbitrary to regular representations over `ℂ`
  for the permanent and the hafnian
  (it needs `codim Sing(permₙ) ≥ 5`, von zur Gathen 1987, and dimension theory of
  determinantal varieties). So the unconditional statements `dc_ℂ(perm₅) ≥ 20`,
  `dc_ℂ(perm₆) ≥ 23` and `dc_ℂ(perm₇) ≥ 26` are **not** machine-checked here; only their regular versions are.
* The hypothesis `2 ≠ 0` is necessary (in characteristic 2, `perm = det`).
* Over subfields of `ℝ`, Yabe's bound `dc_ℝ(permₙ) ≥ (n−1)² + 1` (arXiv:1504.00151) gives
  `17` for `n = 5`, `26` for `n = 6` and `37` for `n = 7`; there only the `n = 5` result above
  is new. For `n = 7` the bound of Mignon and Ressayre is `25`.
* The note in `paper/` gives the mathematical proofs of the three bounds above
  (`paper/perm5-arxiv.tar.gz` is the source package for arXiv).

## Verifying

```bash
lake exe cache get      # fetch the Mathlib build cache
lake build              # checks everything with the Lean kernel
./scripts/audit.sh      # no sorry / extra axioms: only propext, Classical.choice, Quot.sound
./scripts/kernels.sh    # leanchecker, lean4lean and nanoda in addition (needs cargo)
```

`./scripts/kernels.sh` re-checks the proof with independent kernel implementations:
[lean4lean](https://github.com/digama0/lean4lean) (all project declarations) and
[nanoda](https://github.com/ammkrn/nanoda_lib) (Rust; the main theorems with their *entire*
dependency closure, about 57,000 declarations including the Mathlib part, permitting only the
three standard axioms). The same steps run in CI (`.github/workflows/lean.yml`). All explicit
computations are done by kernel `decide` (no `native_decide`).

## Structure

| File | Content |
|---|---|
| `PermN/Basic.lean` | `n × n` matrices: finite differences `Δ`, torus weights `w(i,j) = i + n j`, polynomial functions, symmetry, a kernel-friendly recursive permanent over `ℤ` |
| `PermN/Cubic.lean` | the cubic coefficient `c3 z y = [λ³] perm (z + λ y)`; the `3 × 3` permanent does not vanish on a hyperplane |
| `PermN/Schur.lean` | Schur normal form: `b Dᵏ c = 0` for `k < n − 2`, `b Dⁿ⁻² c = permₙ` |
| `PermN/Krylov.lean` | isotropic subspaces, Krylov inequalities for degree 5 and 6, pointwise cubic identities |
| `PermN/Hyperbolic.lean` | codimension-one case via a hyperbolic pair (used for the earlier bounds; kept) |
| `PermN/Torus.lean` | torus degeneration to the leading cells, for polynomial functions and for a hyperplane condition |
| `PermN/Matching.lean` | Hall/König-type statements on the grid, pattern embeddings, transport of witnesses |
| `PermN/Limit.lean` | limit lemma: kernels of a polynomial matrix of rank `≤ c` have a limit of codimension `≤ c` at `t = 0` |
| `PermN/Codim.lean` | general codimension case: a subspace of codimension `≤ h + d − n²` in the kernel of the Hessian on which `c3` vanishes, and its torus degeneration |
| `PermN/NoVanish.lean` | cubic forms that do not vanish on large subspaces: `perm₃` (codim 2), the sum of the `3 × 3` subpermanents of a `3 × 4` matrix (codim 3), `x₀x₁x₂ + x₃x₄x₅ + x₆x₇x₈` (codim 1) |
| `PermN/General.lean` | degree-independent line expansion, gradient/Hessian/cubic identification, pointwise cubic identity; Krylov inequality for degree 7 |
| `PermN/ABP.lean` | algebraic branching programs; a program whose function vanishes at `0` gives a regular determinantal representation |
| `PermN/SchurHom.lean` | Schur normal form for a homogeneous function on a vector space |
| `PermN/Budget.lean` | the Krylov inequalities and the codimension map with the dimension bound for isotropic subspaces as a parameter |
| `PermN/Symm.lean` | the dimension bounds in the general case and in the symmetric case |
| `PermN/SymmUpper.lean` | a symmetric representation of size `2h + 1` from a block normal form and from a branching program |
| `PermN/SymmSchur.lean` | normal form of a symmetric regular representation (congruence to a diagonal matrix) |
| `Perm5/*.lean` | combinatorics, kernel-computed witnesses and the main theorem for `n = 5` |
| `Perm6/*.lean` | the same for `n = 6` |
| `Perm7/*.lean` | the same for `n = 7` |
| `Chow/*.lean` | `F_{r,5}`: line expansion, a cubic form that does not vanish on large subspaces, lower bound `4r + 1`, matching upper bound, branching programs, representations without the regularity hypothesis |
| `PermN/Unrestricted.lean` | a constant part of corank `s ≥ 2`: vanishing to order `s` at the origin and a prime ideal of height `≤ 2s` (`≤ 2s − 1` symmetric) containing all partial derivatives (Krull's height theorem) |
| `PermN/TorusGen.lean` | torus degeneration for functions on `σ → F` with arbitrary injective weights |
| `Hafnian/*.lean` | the hafnian as a sum over perfect matchings; coefficients at a matching; the Erdős–Gallai bound by compression; lower bounds for the orders 8, 10, 12 and 14 |

## Proof outline

From the normal form, `K = ker b ∩ ker c` and `d = dim K`. Let `h = m − 1` and `c = h + d − n²`.

* Isotropy gives `c ≥ 0`; a nonsingular `k × k` Hessian minor at a point of `K` gives
  `h ≥ 25 − d + k` (`n = 5`), `2h ≥ 2(36 − d) + 3k` (`n = 6`) and `h ≥ 49 − d + 2k` (`n = 7`).
* For each `z ∈ K` there is a subspace of codimension `≤ c`, inside the kernel of the Hessian
  at `z`, on which `c3 z ·` vanishes. The torus degeneration and a limit lemma for kernels of
  polynomial matrices move this statement to 0/1 patterns among the leading cells.
* At a matching of size `n − 3`, `c3` is a `3 × 3` permanent (contradiction for `c ≤ 2`).
  At `n − 3` full rows, `c3` contains the sum of the `3 × 3` subpermanents of a `3 × 4` matrix
  (contradiction for `c ≤ 3`). For `n = 5` and three rows in four columns, `c3` restricted to
  the kernel of the Hessian is `−2(x₀x₁x₂ + x₃x₄x₅ + x₆x₇x₈)` (contradiction for `c ≤ 5`).
* The remaining cases have many leading cells. König-type statements give a pattern, and a
  kernel-computed 0/1 witness gives a Hessian minor that is too large. All witness
  determinants are, up to sign, powers of 2.
