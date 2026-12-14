# perm5 — Lean 4 proofs that rdc(perm₅) ≥ 18 and rdc(perm₆) ≥ 21

Complete, machine-checked proofs (Lean 4 + Mathlib, no `sorry`, no extra axioms) of:

> **Theorem.** Let `F` be an infinite field with `2 ≠ 0`, and let `n ∈ {5, 6}`.
> If `A₀ ∈ Mₘ(F)` and a linear map `A₁ : Mₙ(F) → Mₘ(F)` satisfy `det (A₀ + A₁ X) = permₙ X`
> for all `X`, and `rank A₀ = m − 1` (a *regular* determinantal representation), then
> `m ≥ 18` for `n = 5` and `m ≥ 21` for `n = 6`.

```lean
theorem Perm5.rdc_perm5_ge_18 [Field F] [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : M5 F →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hdet : ∀ X : M5 F, (A₀ + A₁ X).det = X.permanent) (hreg : A₀.rank + 1 = m) :
    18 ≤ m

theorem Perm6.rdc_perm6_ge_21 [Field F] [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : M6 F →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hdet : ∀ X : M6 F, (A₀ + A₁ X).det = X.permanent) (hreg : A₀.rank + 1 = m) :
    21 ≤ m
```

`permₙ` is Mathlib's `Matrix.permanent`. Each theorem has the variants `_scaled`
(`det = c · permₙ` for any `c ≠ 0`), `'` (linear part given by coefficient matrices) and
`_complex` (`F = ℂ`).

## Scope — what is and is not proved

* **Proved:** the bounds for *regular* representations (`rank A₀ = m − 1`).
* **Not formalised:** the reduction from arbitrary to regular representations over `ℂ`
  (it needs `codim Sing(permₙ) ≥ 5`, von zur Gathen 1987, and dimension theory of
  determinantal varieties). So the unconditional statements `dc_ℂ(perm₅) ≥ 18` and
  `dc_ℂ(perm₆) ≥ 21` are **not** machine-checked here; only their regular versions are.
* The hypothesis `2 ≠ 0` is necessary (in characteristic 2, `perm = det`).
* Over subfields of `ℝ`, Yabe's bound `dc_ℝ(permₙ) ≥ (n−1)² + 1` (arXiv:1504.00151) gives
  `17` for `n = 5` and `26` for `n = 6`; there the `n = 6` result above is not new.
* The note in `paper/` gives the mathematical proofs of both bounds (the earlier bound `17`
  for `n = 5` is still available as `Perm5.rdc_perm5_ge_17`).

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
| `PermN/Hyperbolic.lean` | codimension-one case: hyperbolic pair in `U^⊥/U` and the resulting bilinear form |
| `PermN/Torus.lean` | torus degeneration to the leading cells, for polynomial functions and for a hyperplane condition |
| `PermN/Matching.lean` | Hall/König-type statements on the grid, pattern embeddings, transport of witnesses |
| `Perm5/*.lean` | combinatorics, kernel-computed witnesses and the main theorem for `n = 5` |
| `Perm6/*.lean` | the same for `n = 6` |

## Proof outline

From the normal form, `K = ker b ∩ ker c` and `d = dim K`. Let `h = m − 1`.

* Isotropy gives `h ≥ n² − d`; a nonsingular `k × k` Hessian minor at a point of `K` gives
  `h ≥ 25 − d + k` (`n = 5`) and `2h ≥ 2(36 − d) + 3k` (`n = 6`).
* If `h ≤ n² − d + 1`, there is a bilinear form `lam` on `K × Mₙ` such that `c3 z ·` vanishes
  on the kernel of `lam z ·`. The torus degeneration moves this to a matching of size `n − 3`
  among the leading cells, where `c3` is a `3 × 3` permanent. This is a contradiction.
* The remaining cases have many leading cells. König-type statements give a pattern, and a
  kernel-computed 0/1 witness gives a Hessian minor that is too large.
