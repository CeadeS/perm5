/-
The Krylov chain bounds for the Pfaffians of order `8, …, 22`:

| `n` | `N` | `B₁` | `B₂` | `dc ≥` | `sdc ≥` |
|-----|-----|------|------|--------|---------|
| 4   | 28 | 13 | 7 | 19 | 37 |
| 5   | 45 | 24 | 17 | 28 | 55 |
| 6   | 66 | 38 | 30 | 37 | 73 |
| 7   | 91 | 55 | 46 | 46 | 91 |
| 8   | 120 | 78 | 65 | 56 | 111 |
| 9   | 153 | 105 | 87 | 67 | 133 |
| 10   | 190 | 136 | 112 | 76 | 151 |
| 11   | 231 | 171 | 140 | 85 | 169 |

`B₁`, `B₂` are the Erdős–Gallai bounds for graphs on `2 n` vertices without a matching of size
`n - 1`, `n - 2`; they are checked numerically through `eg_num`.
-/
import Pfaffian.Chain

open Finset Matrix

noncomputable section

namespace Pfaffian

open Hafnian

/-- The Erdős–Gallai bound through the explicit counts of `card_below_le` and `card_cross_le`. -/
theorem eg_num {m : ℕ} (t B : ℕ) (hm : 2 * t + 2 ≤ m) (T : Finset (Edge m))
    (hno : ¬ HasMatching T (t + 1))
    (hB : ∀ a : Fin (t + 1), (2 * t + 1 - a.val).choose 2 + a.val * (m - (2 * t + 1 - a.val)) ≤ B) :
    T.card ≤ B := by
  classical
  refine eg_bound T t hm hno B fun a => ?_
  have ha := a.isLt
  set L := 2 * t + 1 - a.val with hL
  have hsub : (univ.filter fun e : Edge m =>
      e.1.1.val < a.val ∨ e.1.2.val < 2 * t + 1 - a.val)
      ⊆ (univ.filter fun e : Edge m => e.1.2.val < L) ∪
        (univ.filter fun e : Edge m => e.1.1.val < a.val ∧ L ≤ e.1.2.val) := by
    intro e he
    rw [Finset.mem_filter] at he
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h2 : e.1.2.val < L
    · exact Or.inl ⟨Finset.mem_univ _, h2⟩
    · refine Or.inr ⟨Finset.mem_univ _, ?_, by omega⟩
      rcases he.2 with h1 | h1
      · exact h1
      · exact absurd h1 (by omega)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    ((Nat.add_le_add (card_below_le L (by omega)) (card_cross_le a.val L)).trans (hB a)))

variable {F : Type*} [Field F] [Infinite F] {k : ℕ}


theorem egA8 (T : Finset (Edge (2 * 4))) (h : ¬ HasMatching T (4 - 1)) : T.card ≤ 13 :=
  eg_num 2 13 (by norm_num) T h (by decide)
theorem egB8 (T : Finset (Edge (2 * 4))) (h : ¬ HasMatching T (4 - 2)) : T.card ≤ 7 :=
  eg_num 1 7 (by norm_num) T h (by decide)
theorem cardE8 : Fintype.card (Edge (2 * 4)) = 28 := by rw [card_edge_eq]; rfl

/-- **`dc(pf_{8}) ≥ 19`**, over every infinite field with `2 ≠ 0`. -/
theorem dc_pf8_chain (h2 : (2 : F) ≠ 0) {A₀ : Matrix (Fin k) (Fin k) F}
    {A₁ : (Edge (2 * 4) → F) →ₗ[F] Matrix (Fin k) (Fin k) F}
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) : 19 ≤ k := by
  have := dc_pf_chain h2 (n := 4) (by norm_num) 13 7 egA8 egB8 A₀ A₁ hdet
  rw [cardE8] at this
  norm_num at this
  omega

/-- **`sdc(pf_{8}) ≥ 37`**, over every infinite field with `2 ≠ 0`. -/
theorem sdc_pf8_chain (h2 : (2 : F) ≠ 0) {A₀ : Matrix (Fin k) (Fin k) F}
    {A₁ : (Edge (2 * 4) → F) →ₗ[F] Matrix (Fin k) (Fin k) F}
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ x, (A₁ x)ᵀ = A₁ x)
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) : 37 ≤ k := by
  have := sdc_pf_chain h2 (n := 4) (by norm_num) 13 7 egA8 egB8 A₀ A₁ hsym₀ hsym₁ hdet
  rw [cardE8] at this
  norm_num at this
  omega


theorem egA10 (T : Finset (Edge (2 * 5))) (h : ¬ HasMatching T (5 - 1)) : T.card ≤ 24 :=
  eg_num 3 24 (by norm_num) T h (by decide)
theorem egB10 (T : Finset (Edge (2 * 5))) (h : ¬ HasMatching T (5 - 2)) : T.card ≤ 17 :=
  eg_num 2 17 (by norm_num) T h (by decide)
theorem cardE10 : Fintype.card (Edge (2 * 5)) = 45 := by rw [card_edge_eq]; rfl

/-- **`dc(pf_{10}) ≥ 28`**, over every infinite field with `2 ≠ 0`. -/
theorem dc_pf10_chain (h2 : (2 : F) ≠ 0) {A₀ : Matrix (Fin k) (Fin k) F}
    {A₁ : (Edge (2 * 5) → F) →ₗ[F] Matrix (Fin k) (Fin k) F}
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) : 28 ≤ k := by
  have := dc_pf_chain h2 (n := 5) (by norm_num) 24 17 egA10 egB10 A₀ A₁ hdet
  rw [cardE10] at this
  norm_num at this
  omega

/-- **`sdc(pf_{10}) ≥ 55`**, over every infinite field with `2 ≠ 0`. -/
theorem sdc_pf10_chain (h2 : (2 : F) ≠ 0) {A₀ : Matrix (Fin k) (Fin k) F}
    {A₁ : (Edge (2 * 5) → F) →ₗ[F] Matrix (Fin k) (Fin k) F}
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ x, (A₁ x)ᵀ = A₁ x)
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) : 55 ≤ k := by
  have := sdc_pf_chain h2 (n := 5) (by norm_num) 24 17 egA10 egB10 A₀ A₁ hsym₀ hsym₁ hdet
  rw [cardE10] at this
  norm_num at this
  omega


theorem egA12 (T : Finset (Edge (2 * 6))) (h : ¬ HasMatching T (6 - 1)) : T.card ≤ 38 :=
  eg_num 4 38 (by norm_num) T h (by decide)
theorem egB12 (T : Finset (Edge (2 * 6))) (h : ¬ HasMatching T (6 - 2)) : T.card ≤ 30 :=
  eg_num 3 30 (by norm_num) T h (by decide)
theorem cardE12 : Fintype.card (Edge (2 * 6)) = 66 := by rw [card_edge_eq]; rfl

/-- **`dc(pf_{12}) ≥ 37`**, over every infinite field with `2 ≠ 0`. -/
theorem dc_pf12_chain (h2 : (2 : F) ≠ 0) {A₀ : Matrix (Fin k) (Fin k) F}
    {A₁ : (Edge (2 * 6) → F) →ₗ[F] Matrix (Fin k) (Fin k) F}
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) : 37 ≤ k := by
  have := dc_pf_chain h2 (n := 6) (by norm_num) 38 30 egA12 egB12 A₀ A₁ hdet
  rw [cardE12] at this
  norm_num at this
  omega

/-- **`sdc(pf_{12}) ≥ 73`**, over every infinite field with `2 ≠ 0`. -/
theorem sdc_pf12_chain (h2 : (2 : F) ≠ 0) {A₀ : Matrix (Fin k) (Fin k) F}
    {A₁ : (Edge (2 * 6) → F) →ₗ[F] Matrix (Fin k) (Fin k) F}
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ x, (A₁ x)ᵀ = A₁ x)
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) : 73 ≤ k := by
  have := sdc_pf_chain h2 (n := 6) (by norm_num) 38 30 egA12 egB12 A₀ A₁ hsym₀ hsym₁ hdet
  rw [cardE12] at this
  norm_num at this
  omega


theorem egA14 (T : Finset (Edge (2 * 7))) (h : ¬ HasMatching T (7 - 1)) : T.card ≤ 55 :=
  eg_num 5 55 (by norm_num) T h (by decide)
theorem egB14 (T : Finset (Edge (2 * 7))) (h : ¬ HasMatching T (7 - 2)) : T.card ≤ 46 :=
  eg_num 4 46 (by norm_num) T h (by decide)
theorem cardE14 : Fintype.card (Edge (2 * 7)) = 91 := by rw [card_edge_eq]; rfl

/-- **`dc(pf_{14}) ≥ 46`**, over every infinite field with `2 ≠ 0`. -/
theorem dc_pf14_chain (h2 : (2 : F) ≠ 0) {A₀ : Matrix (Fin k) (Fin k) F}
    {A₁ : (Edge (2 * 7) → F) →ₗ[F] Matrix (Fin k) (Fin k) F}
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) : 46 ≤ k := by
  have := dc_pf_chain h2 (n := 7) (by norm_num) 55 46 egA14 egB14 A₀ A₁ hdet
  rw [cardE14] at this
  norm_num at this
  omega

/-- **`sdc(pf_{14}) ≥ 91`**, over every infinite field with `2 ≠ 0`. -/
theorem sdc_pf14_chain (h2 : (2 : F) ≠ 0) {A₀ : Matrix (Fin k) (Fin k) F}
    {A₁ : (Edge (2 * 7) → F) →ₗ[F] Matrix (Fin k) (Fin k) F}
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ x, (A₁ x)ᵀ = A₁ x)
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) : 91 ≤ k := by
  have := sdc_pf_chain h2 (n := 7) (by norm_num) 55 46 egA14 egB14 A₀ A₁ hsym₀ hsym₁ hdet
  rw [cardE14] at this
  norm_num at this
  omega


theorem egA16 (T : Finset (Edge (2 * 8))) (h : ¬ HasMatching T (8 - 1)) : T.card ≤ 78 :=
  eg_num 6 78 (by norm_num) T h (by decide)
theorem egB16 (T : Finset (Edge (2 * 8))) (h : ¬ HasMatching T (8 - 2)) : T.card ≤ 65 :=
  eg_num 5 65 (by norm_num) T h (by decide)
theorem cardE16 : Fintype.card (Edge (2 * 8)) = 120 := by rw [card_edge_eq]; rfl

/-- **`dc(pf_{16}) ≥ 56`**, over every infinite field with `2 ≠ 0`. -/
theorem dc_pf16_chain (h2 : (2 : F) ≠ 0) {A₀ : Matrix (Fin k) (Fin k) F}
    {A₁ : (Edge (2 * 8) → F) →ₗ[F] Matrix (Fin k) (Fin k) F}
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) : 56 ≤ k := by
  have := dc_pf_chain h2 (n := 8) (by norm_num) 78 65 egA16 egB16 A₀ A₁ hdet
  rw [cardE16] at this
  norm_num at this
  omega

/-- **`sdc(pf_{16}) ≥ 111`**, over every infinite field with `2 ≠ 0`. -/
theorem sdc_pf16_chain (h2 : (2 : F) ≠ 0) {A₀ : Matrix (Fin k) (Fin k) F}
    {A₁ : (Edge (2 * 8) → F) →ₗ[F] Matrix (Fin k) (Fin k) F}
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ x, (A₁ x)ᵀ = A₁ x)
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) : 111 ≤ k := by
  have := sdc_pf_chain h2 (n := 8) (by norm_num) 78 65 egA16 egB16 A₀ A₁ hsym₀ hsym₁ hdet
  rw [cardE16] at this
  norm_num at this
  omega


theorem egA18 (T : Finset (Edge (2 * 9))) (h : ¬ HasMatching T (9 - 1)) : T.card ≤ 105 :=
  eg_num 7 105 (by norm_num) T h (by decide)
theorem egB18 (T : Finset (Edge (2 * 9))) (h : ¬ HasMatching T (9 - 2)) : T.card ≤ 87 :=
  eg_num 6 87 (by norm_num) T h (by decide)
theorem cardE18 : Fintype.card (Edge (2 * 9)) = 153 := by rw [card_edge_eq]; rfl

/-- **`dc(pf_{18}) ≥ 67`**, over every infinite field with `2 ≠ 0`. -/
theorem dc_pf18_chain (h2 : (2 : F) ≠ 0) {A₀ : Matrix (Fin k) (Fin k) F}
    {A₁ : (Edge (2 * 9) → F) →ₗ[F] Matrix (Fin k) (Fin k) F}
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) : 67 ≤ k := by
  have := dc_pf_chain h2 (n := 9) (by norm_num) 105 87 egA18 egB18 A₀ A₁ hdet
  rw [cardE18] at this
  norm_num at this
  omega

/-- **`sdc(pf_{18}) ≥ 133`**, over every infinite field with `2 ≠ 0`. -/
theorem sdc_pf18_chain (h2 : (2 : F) ≠ 0) {A₀ : Matrix (Fin k) (Fin k) F}
    {A₁ : (Edge (2 * 9) → F) →ₗ[F] Matrix (Fin k) (Fin k) F}
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ x, (A₁ x)ᵀ = A₁ x)
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) : 133 ≤ k := by
  have := sdc_pf_chain h2 (n := 9) (by norm_num) 105 87 egA18 egB18 A₀ A₁ hsym₀ hsym₁ hdet
  rw [cardE18] at this
  norm_num at this
  omega


theorem egA20 (T : Finset (Edge (2 * 10))) (h : ¬ HasMatching T (10 - 1)) : T.card ≤ 136 :=
  eg_num 8 136 (by norm_num) T h (by decide)
theorem egB20 (T : Finset (Edge (2 * 10))) (h : ¬ HasMatching T (10 - 2)) : T.card ≤ 112 :=
  eg_num 7 112 (by norm_num) T h (by decide)
theorem cardE20 : Fintype.card (Edge (2 * 10)) = 190 := by rw [card_edge_eq]; rfl

/-- **`dc(pf_{20}) ≥ 76`**, over every infinite field with `2 ≠ 0`. -/
theorem dc_pf20_chain (h2 : (2 : F) ≠ 0) {A₀ : Matrix (Fin k) (Fin k) F}
    {A₁ : (Edge (2 * 10) → F) →ₗ[F] Matrix (Fin k) (Fin k) F}
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) : 76 ≤ k := by
  have := dc_pf_chain h2 (n := 10) (by norm_num) 136 112 egA20 egB20 A₀ A₁ hdet
  rw [cardE20] at this
  norm_num at this
  omega

/-- **`sdc(pf_{20}) ≥ 151`**, over every infinite field with `2 ≠ 0`. -/
theorem sdc_pf20_chain (h2 : (2 : F) ≠ 0) {A₀ : Matrix (Fin k) (Fin k) F}
    {A₁ : (Edge (2 * 10) → F) →ₗ[F] Matrix (Fin k) (Fin k) F}
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ x, (A₁ x)ᵀ = A₁ x)
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) : 151 ≤ k := by
  have := sdc_pf_chain h2 (n := 10) (by norm_num) 136 112 egA20 egB20 A₀ A₁ hsym₀ hsym₁ hdet
  rw [cardE20] at this
  norm_num at this
  omega


theorem egA22 (T : Finset (Edge (2 * 11))) (h : ¬ HasMatching T (11 - 1)) : T.card ≤ 171 :=
  eg_num 9 171 (by norm_num) T h (by decide)
theorem egB22 (T : Finset (Edge (2 * 11))) (h : ¬ HasMatching T (11 - 2)) : T.card ≤ 140 :=
  eg_num 8 140 (by norm_num) T h (by decide)
theorem cardE22 : Fintype.card (Edge (2 * 11)) = 231 := by rw [card_edge_eq]; rfl

/-- **`dc(pf_{22}) ≥ 85`**, over every infinite field with `2 ≠ 0`. -/
theorem dc_pf22_chain (h2 : (2 : F) ≠ 0) {A₀ : Matrix (Fin k) (Fin k) F}
    {A₁ : (Edge (2 * 11) → F) →ₗ[F] Matrix (Fin k) (Fin k) F}
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) : 85 ≤ k := by
  have := dc_pf_chain h2 (n := 11) (by norm_num) 171 140 egA22 egB22 A₀ A₁ hdet
  rw [cardE22] at this
  norm_num at this
  omega

/-- **`sdc(pf_{22}) ≥ 169`**, over every infinite field with `2 ≠ 0`. -/
theorem sdc_pf22_chain (h2 : (2 : F) ≠ 0) {A₀ : Matrix (Fin k) (Fin k) F}
    {A₁ : (Edge (2 * 11) → F) →ₗ[F] Matrix (Fin k) (Fin k) F}
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ x, (A₁ x)ᵀ = A₁ x)
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) : 169 ≤ k := by
  have := sdc_pf_chain h2 (n := 11) (by norm_num) 171 140 egA22 egB22 A₀ A₁ hsym₀ hsym₁ hdet
  rw [cardE22] at this
  norm_num at this
  omega


end Pfaffian
