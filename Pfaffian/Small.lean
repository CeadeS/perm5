/-
The Pfaffians of order `6, 8, 10, 12, 14, 16`: lower bounds for the determinantal complexity
(`dc`) and the symmetric determinantal complexity (`sdc`), over every infinite field
(with `2 ≠ 0` for `sdc`), without any regularity assumption.

| order `2 n` | `dc ≥` | `sdc ≥` |
|-------------|--------|---------|
| 6           | 11     | 21      |
| 8           | 16     | 31      |
| 10          | 22     | 43      |
| 12          | 29     | 57      |
| 14          | 37     | 73      |
| 16          | 43     | 85      |

The Erdős–Gallai bounds for graphs on `2 n` vertices without a matching of size `n - 1` are
checked by `decide` (`Hafnian.eg_bound`).
-/
import Pfaffian.Main

open Finset Matrix

noncomputable section

namespace Pfaffian

open Hafnian

variable {F : Type*} [Field F] [Infinite F] {k : ℕ}

theorem eg6 (T : Finset (Edge (2 * 3))) (h : ¬ HasMatching T (3 - 1)) : T.card ≤ 5 :=
  eg_bound T 1 (by norm_num) h 5 (by decide)
theorem eg8 (T : Finset (Edge (2 * 4))) (h : ¬ HasMatching T (4 - 1)) : T.card ≤ 13 :=
  eg_bound T 2 (by norm_num) h 13 (by decide)
theorem eg10 (T : Finset (Edge (2 * 5))) (h : ¬ HasMatching T (5 - 1)) : T.card ≤ 24 :=
  eg_bound T 3 (by norm_num) h 24 (by decide)
theorem eg12 (T : Finset (Edge (2 * 6))) (h : ¬ HasMatching T (6 - 1)) : T.card ≤ 38 :=
  eg_bound T 4 (by norm_num) h 38 (by decide)
theorem eg14' (T : Finset (Edge (2 * 7))) (h : ¬ HasMatching T (7 - 1)) : T.card ≤ 55 :=
  eg_bound T 5 (by norm_num) h 55 (by decide)
theorem eg16 (T : Finset (Edge (2 * 8))) (h : ¬ HasMatching T (8 - 1)) : T.card ≤ 78 :=
  eg_bound T 6 (by norm_num) h 78 (by decide)

theorem card_edge6 : Fintype.card (Edge (2 * 3)) = 15 := by decide

/-- **`dc(pf_6) ≥ 11`.** -/
theorem dc_pf6_ge {A₀ : Matrix (Fin k) (Fin k) F}
    {A₁ : (Edge (2 * 3) → F) →ₗ[F] Matrix (Fin k) (Fin k) F}
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) : 11 ≤ k := by
  have := dc_pf_ge (by norm_num) 5 eg6 A₀ A₁ hdet
  rw [card_edge6] at this
  omega

/-- **`sdc(pf_6) ≥ 21`.** -/
theorem sdc_pf6_ge (h2 : (2 : F) ≠ 0) {A₀ : Matrix (Fin k) (Fin k) F}
    {A₁ : (Edge (2 * 3) → F) →ₗ[F] Matrix (Fin k) (Fin k) F}
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ x, (A₁ x)ᵀ = A₁ x)
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) : 21 ≤ k := by
  have := sdc_pf_ge h2 (by norm_num) 5 eg6 A₀ A₁ hsym₀ hsym₁ hdet
  rw [card_edge6] at this
  omega

theorem card_edge8 : Fintype.card (Edge (2 * 4)) = 28 := by decide

/-- **`dc(pf_8) ≥ 16`.** -/
theorem dc_pf8_ge {A₀ : Matrix (Fin k) (Fin k) F}
    {A₁ : (Edge (2 * 4) → F) →ₗ[F] Matrix (Fin k) (Fin k) F}
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) : 16 ≤ k := by
  have := dc_pf_ge (by norm_num) 13 eg8 A₀ A₁ hdet
  rw [card_edge8] at this
  omega

/-- **`sdc(pf_8) ≥ 31`.** -/
theorem sdc_pf8_ge (h2 : (2 : F) ≠ 0) {A₀ : Matrix (Fin k) (Fin k) F}
    {A₁ : (Edge (2 * 4) → F) →ₗ[F] Matrix (Fin k) (Fin k) F}
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ x, (A₁ x)ᵀ = A₁ x)
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) : 31 ≤ k := by
  have := sdc_pf_ge h2 (by norm_num) 13 eg8 A₀ A₁ hsym₀ hsym₁ hdet
  rw [card_edge8] at this
  omega

theorem card_edge10 : Fintype.card (Edge (2 * 5)) = 45 := by decide

/-- **`dc(pf_10) ≥ 22`.** -/
theorem dc_pf10_ge {A₀ : Matrix (Fin k) (Fin k) F}
    {A₁ : (Edge (2 * 5) → F) →ₗ[F] Matrix (Fin k) (Fin k) F}
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) : 22 ≤ k := by
  have := dc_pf_ge (by norm_num) 24 eg10 A₀ A₁ hdet
  rw [card_edge10] at this
  omega

/-- **`sdc(pf_10) ≥ 43`.** -/
theorem sdc_pf10_ge (h2 : (2 : F) ≠ 0) {A₀ : Matrix (Fin k) (Fin k) F}
    {A₁ : (Edge (2 * 5) → F) →ₗ[F] Matrix (Fin k) (Fin k) F}
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ x, (A₁ x)ᵀ = A₁ x)
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) : 43 ≤ k := by
  have := sdc_pf_ge h2 (by norm_num) 24 eg10 A₀ A₁ hsym₀ hsym₁ hdet
  rw [card_edge10] at this
  omega

theorem card_edge12 : Fintype.card (Edge (2 * 6)) = 66 := by decide

/-- **`dc(pf_12) ≥ 29`.** -/
theorem dc_pf12_ge {A₀ : Matrix (Fin k) (Fin k) F}
    {A₁ : (Edge (2 * 6) → F) →ₗ[F] Matrix (Fin k) (Fin k) F}
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) : 29 ≤ k := by
  have := dc_pf_ge (by norm_num) 38 eg12 A₀ A₁ hdet
  rw [card_edge12] at this
  omega

/-- **`sdc(pf_12) ≥ 57`.** -/
theorem sdc_pf12_ge (h2 : (2 : F) ≠ 0) {A₀ : Matrix (Fin k) (Fin k) F}
    {A₁ : (Edge (2 * 6) → F) →ₗ[F] Matrix (Fin k) (Fin k) F}
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ x, (A₁ x)ᵀ = A₁ x)
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) : 57 ≤ k := by
  have := sdc_pf_ge h2 (by norm_num) 38 eg12 A₀ A₁ hsym₀ hsym₁ hdet
  rw [card_edge12] at this
  omega

theorem card_edge14 : Fintype.card (Edge (2 * 7)) = 91 := by decide

/-- **`dc(pf_14) ≥ 37`.** -/
theorem dc_pf14_ge {A₀ : Matrix (Fin k) (Fin k) F}
    {A₁ : (Edge (2 * 7) → F) →ₗ[F] Matrix (Fin k) (Fin k) F}
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) : 37 ≤ k := by
  have := dc_pf_ge (by norm_num) 55 eg14' A₀ A₁ hdet
  rw [card_edge14] at this
  omega

/-- **`sdc(pf_14) ≥ 73`.** -/
theorem sdc_pf14_ge (h2 : (2 : F) ≠ 0) {A₀ : Matrix (Fin k) (Fin k) F}
    {A₁ : (Edge (2 * 7) → F) →ₗ[F] Matrix (Fin k) (Fin k) F}
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ x, (A₁ x)ᵀ = A₁ x)
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) : 73 ≤ k := by
  have := sdc_pf_ge h2 (by norm_num) 55 eg14' A₀ A₁ hsym₀ hsym₁ hdet
  rw [card_edge14] at this
  omega

set_option maxRecDepth 20000 in
theorem card_edge16 : Fintype.card (Edge (2 * 8)) = 120 := by decide

/-- **`dc(pf_16) ≥ 43`.** -/
theorem dc_pf16_ge {A₀ : Matrix (Fin k) (Fin k) F}
    {A₁ : (Edge (2 * 8) → F) →ₗ[F] Matrix (Fin k) (Fin k) F}
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) : 43 ≤ k := by
  have := dc_pf_ge (by norm_num) 78 eg16 A₀ A₁ hdet
  rw [card_edge16] at this
  omega

/-- **`sdc(pf_16) ≥ 85`.** -/
theorem sdc_pf16_ge (h2 : (2 : F) ≠ 0) {A₀ : Matrix (Fin k) (Fin k) F}
    {A₁ : (Edge (2 * 8) → F) →ₗ[F] Matrix (Fin k) (Fin k) F}
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ x, (A₁ x)ᵀ = A₁ x)
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) : 85 ≤ k := by
  have := sdc_pf_ge h2 (by norm_num) 78 eg16 A₀ A₁ hsym₀ hsym₁ hdet
  rw [card_edge16] at this
  omega

end Pfaffian
