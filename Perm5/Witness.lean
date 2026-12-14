/-
Explicit witnesses for the 5×5 permanent: values of finite differences at 0/1 matrices in
standard position (kernel-checked over `ℤ`), and the contradiction for the cubic coefficient.
-/
import Perm5.Combinatorics

open Matrix Finset Polynomial PermN

namespace Perm5

/-- Transposition of a list of cells. -/
def swapC {κ : Type} (f : κ → Cell 5) : κ → Cell 5 := fun i => ((f i).2, (f i).1)

/-- Row cells for the rank-4 witness. -/
def Pc4 : Fin 4 → Cell 5 := ![(3, 3), (4, 4), (3, 4), (4, 3)]
/-- Column cells for the rank-4 witness. -/
def Qc4 : Fin 4 → Cell 5 := ![(4, 4), (3, 3), (4, 3), (3, 4)]
/-- Gram matrix of the rank-4 witness: the identity. -/
def g4 : Fin 4 → Fin 4 → ℤ := fun i j => if i = j then 1 else 0

/-- Cells in rows 3 and 4, columns `0, 1, 2`. -/
def PcR : Fin 3 ⊕ Fin 3 → Cell 5 :=
  Sum.elim (fun a => (3, Fin.castLE (by norm_num) a)) (fun a => (4, Fin.castLE (by norm_num) a))
/-- Cells in rows 4 and 3, columns `0, 1, 2`. -/
def QcR : Fin 3 ⊕ Fin 3 → Cell 5 :=
  Sum.elim (fun a => (4, Fin.castLE (by norm_num) a)) (fun a => (3, Fin.castLE (by norm_num) a))
/-- Cells in rows 3 and 4, columns `0, 1, 2, 3`. -/
def PcR8 : Fin 4 ⊕ Fin 4 → Cell 5 :=
  Sum.elim (fun a => (3, Fin.castLE (by norm_num) a)) (fun a => (4, Fin.castLE (by norm_num) a))
/-- Cells in rows 4 and 3, columns `0, 1, 2, 3`. -/
def QcR8 : Fin 4 ⊕ Fin 4 → Cell 5 :=
  Sum.elim (fun a => (4, Fin.castLE (by norm_num) a)) (fun a => (3, Fin.castLE (by norm_num) a))
/-- Cells in rows `2, 3, 4`, columns 1 and 2. -/
def PcK : Fin 3 ⊕ Fin 3 → Cell 5 :=
  Sum.elim (fun r => (⟨r.val + 2, by omega⟩, 1)) (fun r => (⟨r.val + 2, by omega⟩, 2))
/-- Cells in rows `2, 3, 4`, columns 2 and 1. -/
def QcK : Fin 3 ⊕ Fin 3 → Cell 5 :=
  Sum.elim (fun r => (⟨r.val + 2, by omega⟩, 2)) (fun r => (⟨r.val + 2, by omega⟩, 1))

/-- `J - I` of size 3. -/
def B1 : Fin 3 → Fin 3 → ℤ := fun a b => if a = b then 0 else 1
/-- `2 (J - I)` of size 3. -/
def B2 : Fin 3 → Fin 3 → ℤ := fun a b => if a = b then 0 else 2
/-- The `4 × 4` block of the rank-8 witness. -/
def B8 : Fin 4 → Fin 4 → ℤ := fun a b =>
  (![![0, 4, 3, 3], ![4, 0, 2, 2], ![3, 2, 0, 2], ![3, 2, 2, 0]] : Fin 4 → Fin 4 → ℤ) a b

theorem w4 : Δ (4, 4) permanent (Ind ℤ (Pdiag (n := 5) 4)) = 1 := by
  simp only [Δ, permanent_eq_permRec]
  decide

theorem w3 : ∀ i j : Fin 4,
    Δ (Pc4 i) (Δ (Qc4 j) permanent) (Ind ℤ (Pdiag (n := 5) 3)) = g4 i j := by
  simp only [Δ, permanent_eq_permRec]
  decide

theorem w8R : ∀ i j : Fin 4 ⊕ Fin 4,
    Δ (PcR8 i) (Δ (QcR8 j) permanent) (Ind ℤ P8R) = gBlock B8 i j := by
  simp only [Δ, permanent_eq_permRec]
  decide

theorem w8C : ∀ i j : Fin 4 ⊕ Fin 4,
    Δ (swapC PcR8 i) (Δ (swapC QcR8 j) permanent) (Ind ℤ (PT P8R)) = gBlock B8 i j := by
  simp only [Δ, permanent_eq_permRec]
  decide

theorem w12R : ∀ i j : Fin 3 ⊕ Fin 3,
    Δ (PcR i) (Δ (QcR j) permanent) (Ind ℤ P12) = gBlock B1 i j := by
  simp only [Δ, permanent_eq_permRec]
  decide

theorem w12C : ∀ i j : Fin 3 ⊕ Fin 3,
    Δ (swapC PcR i) (Δ (swapC QcR j) permanent) (Ind ℤ (PT P12)) = gBlock B1 i j := by
  simp only [Δ, permanent_eq_permRec]
  decide

theorem wKR : ∀ i j : Fin 3 ⊕ Fin 3,
    Δ (PcK i) (Δ (QcK j) permanent) (Ind ℤ PK) = gBlock B2 i j := by
  simp only [Δ, permanent_eq_permRec]
  decide

theorem wKC : ∀ i j : Fin 3 ⊕ Fin 3,
    Δ (swapC PcK i) (Δ (swapC QcK j) permanent) (Ind ℤ (PT PK)) = gBlock B2 i j := by
  simp only [Δ, permanent_eq_permRec]
  decide

theorem det_B1 : (Matrix.of B1).det = 2 := by
  rw [det_fin_three]; decide

theorem det_B2 : (Matrix.of B2).det = 16 := by
  rw [det_fin_three]; decide

theorem det_B8 : (Matrix.of B8).det = -128 := by
  rw [det_succ_row_zero]
  simp only [Fin.sum_univ_succ, det_fin_three]
  decide

section Field

variable {F : Type*} [Field F]

theorem det_g4 : (Matrix.of fun i j => ((g4 i j : ℤ) : F)).det ≠ 0 := by
  have : (Matrix.of fun i j => ((g4 i j : ℤ) : F)) = 1 := by
    ext i j
    by_cases h : i = j
    · subst h; simp [g4]
    · simp [g4, h]
  rw [this, det_one]
  exact one_ne_zero

theorem det_gB1 (h2 : (2 : F) ≠ 0) :
    (Matrix.of fun i j => ((gBlock B1 i j : ℤ) : F)).det ≠ 0 := by
  rw [det_gBlock, det_B1]
  exact pow_ne_zero _ (by exact_mod_cast h2)

theorem det_gB2 (h2 : (2 : F) ≠ 0) :
    (Matrix.of fun i j => ((gBlock B2 i j : ℤ) : F)).det ≠ 0 := by
  rw [det_gBlock, det_B2]
  have : ((16 : ℤ) : F) = 2 ^ 4 := by norm_num
  rw [this]
  exact pow_ne_zero _ (pow_ne_zero _ h2)

theorem det_gB8 (h2 : (2 : F) ≠ 0) :
    (Matrix.of fun i j => ((gBlock B8 i j : ℤ) : F)).det ≠ 0 := by
  rw [det_gBlock, det_B8]
  have : ((-128 : ℤ) : F) = -(2 ^ 7) := by norm_num
  rw [this]
  exact pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero _ h2))

/-- Peeling two unit rows off a `5 × 5` permanent. -/
theorem perm_block5 {R : Type*} [CommRing R] (M : Matrix (Fin 5) (Fin 5) R)
    (h0 : ∀ j, M 0 j = if j = 0 then 1 else 0)
    (h1 : ∀ j : Fin 4, M 1 j.succ = if j = 0 then 1 else 0) :
    M.permanent = (Matrix.of fun a b : Fin 3 => M a.succ.succ b.succ.succ).permanent := by
  rw [permanent_row_zero M h0, permanent_row_zero _ (fun j => h1 j)]
  rfl

/-- At a matching of size 2, the cubic coefficient `c3` does not vanish on a hyperplane. -/
theorem no_hyperplane (ℓ : Mn 5 F →ₗ[F] F)
    (h : ∀ y, ℓ y = 0 → c3 (Ind F (Pdiag (n := 5) 2)) y = 0) : False := by
  obtain ⟨Y, hY0, hYp⟩ := exists_perm3_ne (fun a b : Fin 3 =>
    ℓ (E ((a.succ.succ : Fin 5), (b.succ.succ : Fin 5))))
  let y : Mn 5 F := ∑ a : Fin 3, ∑ b : Fin 3, Y a b • E (a.succ.succ, b.succ.succ)
  have hℓ : ℓ y = 0 := by
    simp only [y, map_sum, map_smul, smul_eq_mul]
    rw [← hY0]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hc := h y hℓ
  have hy0 : ∀ j : Fin 5, y 0 j = 0 := by
    intro j
    simp [y, Matrix.sum_apply, E_apply, Fin.succ_ne_zero]
  have hne1 : ∀ x : Fin 3, (x.succ.succ : Fin 5) ≠ 1 := by decide
  have hy1 : ∀ j : Fin 5, y 1 j = 0 := by
    intro j
    simp [y, Matrix.sum_apply, E_apply, hne1]
  have hyb : ∀ a b : Fin 3, y a.succ.succ b.succ.succ = Y a b := by
    intro a b
    simp only [y, Matrix.sum_apply, Matrix.smul_apply, E_apply, smul_eq_mul, Fin.succ_inj]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'; simp [hb']
    · simp
    · intro a' _ ha'; simp [ha']
    · simp
  have hI0 : ∀ j : Fin 5, Pdiag (n := 5) 2 ((0 : Fin 5), j) ↔ j = 0 := by decide
  have hI1 : ∀ j : Fin 4, Pdiag (n := 5) 2 ((1 : Fin 5), j.succ) ↔ j = 0 := by decide
  have hIb : ∀ a b : Fin 3, ¬Pdiag (n := 5) 2 ((a.succ.succ : Fin 5), (b.succ.succ : Fin 5)) := by
    decide
  have key : linePoly (Ind F (Pdiag (n := 5) 2)) y = X ^ 3 * C Y.permanent := by
    rw [linePoly, perm_block5]
    · have hm : (Matrix.of fun a b : Fin 3 =>
          (Matrix.of fun i j => C (Ind F (Pdiag (n := 5) 2) i j) + X * C (y i j) : Mn 5 F[X])
            a.succ.succ b.succ.succ) = (X : F[X]) • (Y.map C) := by
        ext a b
        simp [Ind, hIb, hyb]
      rw [hm, permanent_smul, ← map_permanent]
      simp
    · intro j
      by_cases hj : j = 0
      · simp [Ind, hI0, hy0, hj]
      · simp [Ind, hI0, hy0, hj]
    · intro j
      by_cases hj : j = 0
      · have hI11 : Pdiag (n := 5) 2 ((1 : Fin 5), (1 : Fin 5)) := by decide
        simp [Ind, hI11, hy1, hj]
      · simp [Ind, hI1, hy1, hj]
  rw [c3, key, coeff_X_pow_mul', coeff_C] at hc
  simp at hc
  exact hYp hc

end Field

end Perm5
