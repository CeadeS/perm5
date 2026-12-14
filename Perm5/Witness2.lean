/-
Further kernel-checked witnesses for the 5×5 permanent: Hessian minors of size 10, 8 and 6
at 0/1 patterns.
-/
import Perm5.Links

open Matrix Finset PermN

namespace Perm5

/-- Cells in rows 3 and 4, all columns. -/
def Pc10 : Fin 5 ⊕ Fin 5 → Cell 5 := Sum.elim (fun a => (3, a)) (fun a => (4, a))
/-- Cells in rows 4 and 3, all columns. -/
def Qc10 : Fin 5 ⊕ Fin 5 → Cell 5 := Sum.elim (fun a => (4, a)) (fun a => (3, a))
/-- Cells in rows 3 and 4, columns `1, …, 4`. -/
def Pc8 : Fin 4 ⊕ Fin 4 → Cell 5 := Sum.elim (fun a => (3, a.succ)) (fun a => (4, a.succ))
/-- Cells in rows 4 and 3, columns `1, …, 4`. -/
def Qc8 : Fin 4 ⊕ Fin 4 → Cell 5 := Sum.elim (fun a => (4, a.succ)) (fun a => (3, a.succ))
/-- Cells in rows 3 and 4, columns `0, 3, 4`. -/
def Pc51 : Fin 3 ⊕ Fin 3 → Cell 5 :=
  Sum.elim (fun a => (3, (![0, 3, 4] : Fin 3 → Fin 5) a)) (fun a => (4, (![0, 3, 4] : Fin 3 → Fin 5) a))
/-- Cells in rows 4 and 3, columns `0, 3, 4`. -/
def Qc51 : Fin 3 ⊕ Fin 3 → Cell 5 :=
  Sum.elim (fun a => (4, (![0, 3, 4] : Fin 3 → Fin 5) a)) (fun a => (3, (![0, 3, 4] : Fin 3 → Fin 5) a))
/-- Cells in rows `2, 3, 4`, columns 4 and 1. -/
def PcKs : Fin 3 ⊕ Fin 3 → Cell 5 :=
  Sum.elim (fun r => (⟨r.val + 2, by omega⟩, 4)) (fun r => (⟨r.val + 2, by omega⟩, 1))
/-- Cells in rows `2, 3, 4`, columns 1 and 4. -/
def QcKs : Fin 3 ⊕ Fin 3 → Cell 5 :=
  Sum.elim (fun r => (⟨r.val + 2, by omega⟩, 1)) (fun r => (⟨r.val + 2, by omega⟩, 4))

/-- The `5 × 5` block of the rank-10 witness. -/
def B10 : Fin 5 → Fin 5 → ℤ := fun a b =>
  (![![0, 2, 1, 1, 2], ![2, 0, 1, 1, 2], ![1, 1, 0, 1, 1], ![1, 1, 1, 0, 1], ![2, 2, 1, 1, 0]] :
    Fin 5 → Fin 5 → ℤ) a b
/-- The `4 × 4` block of the rank-8 witness inside `P12`. -/
def B8a : Fin 4 → Fin 4 → ℤ := fun a b =>
  (![![0, 1, 1, 2], ![1, 0, 1, 1], ![1, 1, 0, 1], ![2, 1, 1, 0]] : Fin 4 → Fin 4 → ℤ) a b
/-- The `4 × 4` block of the rank-8 witness inside `PK`. -/
def B8k : Fin 4 → Fin 4 → ℤ := fun a b =>
  (![![0, 2, 1, 1], ![2, 0, 1, 1], ![1, 1, 0, 1], ![1, 1, 1, 0]] : Fin 4 → Fin 4 → ℤ) a b

theorem w10R : ∀ i j : Fin 5 ⊕ Fin 5,
    Δ (Pc10 i) (Δ (Qc10 j) permanent) (Ind ℤ R10) = gBlock B10 i j := by
  simp only [Δ, permanent_eq_permRec]
  decide

theorem w10C : ∀ i j : Fin 5 ⊕ Fin 5,
    Δ (swapC Pc10 i) (Δ (swapC Qc10 j) permanent) (Ind ℤ (PT R10)) = gBlock B10 i j := by
  simp only [Δ, permanent_eq_permRec]
  decide

theorem w8aR : ∀ i j : Fin 4 ⊕ Fin 4,
    Δ (Pc8 i) (Δ (Qc8 j) permanent) (Ind ℤ R8a) = gBlock B8a i j := by
  simp only [Δ, permanent_eq_permRec]
  decide

theorem w8aC : ∀ i j : Fin 4 ⊕ Fin 4,
    Δ (swapC Pc8 i) (Δ (swapC Qc8 j) permanent) (Ind ℤ (PT R8a)) = gBlock B8a i j := by
  simp only [Δ, permanent_eq_permRec]
  decide

theorem w8kR : ∀ i j : Fin 4 ⊕ Fin 4,
    Δ (Pc8 i) (Δ (Qc8 j) permanent) (Ind ℤ R8k) = gBlock B8k i j := by
  simp only [Δ, permanent_eq_permRec]
  decide

theorem w8kC : ∀ i j : Fin 4 ⊕ Fin 4,
    Δ (swapC Pc8 i) (Δ (swapC Qc8 j) permanent) (Ind ℤ (PT R8k)) = gBlock B8k i j := by
  simp only [Δ, permanent_eq_permRec]
  decide

theorem w51R : ∀ i j : Fin 3 ⊕ Fin 3,
    Δ (Pc51 i) (Δ (Qc51 j) permanent) (Ind ℤ MK51) = gBlock B1 i j := by
  simp only [Δ, permanent_eq_permRec]
  decide

theorem w51C : ∀ i j : Fin 3 ⊕ Fin 3,
    Δ (swapC Pc51 i) (Δ (swapC Qc51 j) permanent) (Ind ℤ (PT MK51)) = gBlock B1 i j := by
  simp only [Δ, permanent_eq_permRec]
  decide

theorem wKsR : ∀ i j : Fin 3 ⊕ Fin 3,
    Δ (PcKs i) (Δ (QcKs j) permanent) (Ind ℤ PKs) = gBlock B2 i j := by
  simp only [Δ, permanent_eq_permRec]
  decide

theorem wKsC : ∀ i j : Fin 3 ⊕ Fin 3,
    Δ (swapC PcKs i) (Δ (swapC QcKs j) permanent) (Ind ℤ (PT PKs)) = gBlock B2 i j := by
  simp only [Δ, permanent_eq_permRec]
  decide

theorem det_B8a : (Matrix.of B8a).det = -4 := by
  rw [det_succ_row_zero]
  simp only [Fin.sum_univ_succ, det_fin_three]
  decide

theorem det_B8k : (Matrix.of B8k).det = -4 := by
  rw [det_succ_row_zero]
  simp only [Fin.sum_univ_succ, det_fin_three]
  decide

theorem det_B10 : (Matrix.of B10).det = 8 := by
  rw [det_succ_row_zero]
  simp only [Fin.sum_univ_succ, det_succ_row_zero (n := 3), det_fin_three]
  decide

section Field

variable {F : Type*} [Field F]

theorem det_gB8a (h2 : (2 : F) ≠ 0) :
    (Matrix.of fun i j => ((gBlock B8a i j : ℤ) : F)).det ≠ 0 := by
  rw [det_gBlock, det_B8a]
  have : ((-4 : ℤ) : F) = -(2 ^ 2) := by norm_num
  rw [this]
  exact pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero _ h2))

theorem det_gB8k (h2 : (2 : F) ≠ 0) :
    (Matrix.of fun i j => ((gBlock B8k i j : ℤ) : F)).det ≠ 0 := by
  rw [det_gBlock, det_B8k]
  have : ((-4 : ℤ) : F) = -(2 ^ 2) := by norm_num
  rw [this]
  exact pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero _ h2))

theorem det_gB10 (h2 : (2 : F) ≠ 0) :
    (Matrix.of fun i j => ((gBlock B10 i j : ℤ) : F)).det ≠ 0 := by
  rw [det_gBlock, det_B10]
  have : ((8 : ℤ) : F) = 2 ^ 3 := by norm_num
  rw [this]
  exact pow_ne_zero _ (pow_ne_zero _ h2)

end Field

end Perm5
