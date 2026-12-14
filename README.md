# perm5 — a Lean 4 proof that rdc(perm₅) ≥ 17

A complete, machine-checked proof (Lean 4 + Mathlib, no `sorry`, no extra axioms) of:

> **Theorem.** Let `F` be an infinite field with `2 ≠ 0`. If `A₀ ∈ Mₘ(F)` and a linear map
> `A₁ : M₅(F) → Mₘ(F)` satisfy `det (A₀ + A₁ X) = perm₅ X` for all `X`, and
> `rank A₀ = m − 1` (a *regular* determinantal representation), then `m ≥ 17`.

```lean
theorem Perm5.rdc_perm5_ge_17 [Field F] [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : M5 F →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hdet : ∀ X : M5 F, (A₀ + A₁ X).det = X.permanent) (hreg : A₀.rank + 1 = m) :
    17 ≤ m
```

`perm₅` is Mathlib's `Matrix.permanent`. Variants `rdc_perm5_ge_17_scaled`
(`det = c · perm₅` for any `c ≠ 0`), `rdc_perm5_ge_17'` (linear part given by 25
coefficient matrices) and `rdc_perm5_complex` (`F = ℂ`) are in `Perm5/Main.lean`.

## Scope — what is and is not proved

* **Proved:** the bound for *regular* representations (`rank A₀ = m − 1`), i.e.
  `rdc_F(perm₅) ≥ 17`.
* **Not formalised:** the reduction from arbitrary to regular representations over `ℂ`
  ("Lemma 1": `codim Sing(perm₅) ≥ 5`, von zur Gathen 1987). That step needs dimension theory
  of determinantal varieties and is *not* part of this repository. So the unconditional
  statement `dc_ℂ(perm₅) ≥ 17` is **not** machine-checked here; only its regular version is.
* The hypothesis `2 ≠ 0` is necessary (in characteristic 2, `perm = det`).

## Verifying

```bash
lake exe cache get      # fetch the Mathlib build cache
lake build              # checks everything with the Lean kernel
./scripts/audit.sh      # no sorry / extra axioms: only propext, Classical.choice, Quot.sound
lake env leanchecker Perm5.Main   # replay a module's declarations (repeat per module)
```

`./scripts/kernels.sh` additionally re-checks the proof with two independent kernel
implementations: [lean4lean](https://github.com/digama0/lean4lean) (all project declarations)
and [nanoda](https://github.com/ammkrn/nanoda_lib) (Rust; the main theorems with their *entire*
dependency closure, about 56,000 declarations including the Mathlib part, permitting only the
three standard axioms).

The same steps run in CI (`.github/workflows/lean.yml`). All explicit computations are done by
kernel `decide` (no `native_decide`).

## Structure

| File | Content |
|---|---|
| `Perm5/Basic.lean` | finite differences `Δ`, torus weights `w(i,j) = i + 5j`, polynomial functions, row/column symmetry, a kernel-friendly recursive permanent over `ℤ` |
| `Perm5/Schur.lean` | Lemma 2: Schur normal form `b c = b D c = b D² c = 0`, `b D³ c = perm₅` (via `F[X]` and the adjugate; no power series) |
| `Perm5/Krylov.lean` | Lemma 3 (isotropic subspace / Krylov inequality) and Lemma 4 (the six-term Lagrangian cubic lemma) |
| `Perm5/Torus.lean` | Lemma 5: elementary torus degeneration to the set of leading cells |
| `Perm5/Combinatorics.lean` | Lemma 6, combinatorics: König-type statements on the 5×5 grid from Hall's theorem |
| `Perm5/Witness.lean` | Lemma 6, witnesses: kernel-computed Hessian minors over `ℤ`, transported to any field and position |
| `Perm5/Main.lean` | assembly and the main theorem |

## Differences from the informal manuscript

The formal proof follows the manuscript's strategy, with these simplifications:

* Gradient, Hessian and third derivatives of `perm₅` are expressed as iterated finite
  differences (exact, because the permanent is affine in each entry); no derivatives needed.
* Only `|pivots| ≥ dim K` is used (no reduced row echelon form, no linear independence).
* For 14 or 15 pivots the witness is the 0/1 indicator of three lines minus one cell, with a
  `6×6` Hessian minor `diag(B, B)`, `B = 4(J − I)`, `det B = 2⁷`; rank 6 already suffices
  (`25 − 15 + 6 = 16`). The manuscript's rank-10 witness is not needed.
* Hessian ranks are certified by a single nonvanishing minor, so no "rank ≤ r iff all minors
  vanish" statement is required.
