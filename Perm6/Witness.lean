/-
Explicit witnesses for the 6×6 permanent (kernel-checked over `ℤ`), and the contradiction
for the cubic coefficient.
-/
import Perm6.Combinatorics

open Matrix Finset Polynomial PermN

namespace Perm6

/-- Transposition of a list of cells. -/
def swapC {κ : Type} (f : κ → Cell 6) : κ → Cell 6 := fun i => ((f i).2, (f i).1)

/-- Row cells for the rank-4 witness. -/
def Pc4 : Fin 4 → Cell 6 := ![(4, 4), (5, 5), (4, 5), (5, 4)]
/-- Column cells for the rank-4 witness. -/
def Qc4 : Fin 4 → Cell 6 := ![(5, 5), (4, 4), (5, 4), (4, 5)]
/-- Gram matrix of the rank-4 witness: the identity. -/
def g4 : Fin 4 → Fin 4 → ℤ := fun i j => if i = j then 1 else 0

/-- Cells in rows 4 and 5, columns `0, 1, 2`. -/
def PcR : Fin 3 ⊕ Fin 3 → Cell 6 :=
  Sum.elim (fun a => (4, Fin.castLE (by norm_num) a)) (fun a => (5, Fin.castLE (by norm_num) a))
/-- Cells in rows 5 and 4, columns `0, 1, 2`. -/
def QcR : Fin 3 ⊕ Fin 3 → Cell 6 :=
  Sum.elim (fun a => (5, Fin.castLE (by norm_num) a)) (fun a => (4, Fin.castLE (by norm_num) a))

/-- `4 (J - I)` of size 3. -/
def B4 : Fin 3 → Fin 3 → ℤ := fun a b => if a = b then 0 else 4

theorem w5 : Δ (5, 5) permanent (Ind ℤ (Pdiag (n := 6) 5)) = 1 := by
  simp only [Δ, permanent_eq_permRec]
  decide

theorem w4 : ∀ i j : Fin 4,
    Δ (Pc4 i) (Δ (Qc4 j) permanent) (Ind ℤ (Pdiag (n := 6) 4)) = g4 i j := by
  simp only [Δ, permanent_eq_permRec]
  decide

theorem w6R : ∀ i j : Fin 3 ⊕ Fin 3,
    Δ (PcR i) (Δ (QcR j) permanent) (Ind ℤ PR6s) = gBlock B4 i j := by
  simp only [Δ, permanent_eq_permRec]
  decide

theorem w6C : ∀ i j : Fin 3 ⊕ Fin 3,
    Δ (swapC PcR i) (Δ (swapC QcR j) permanent) (Ind ℤ (PT PR6s)) = gBlock B4 i j := by
  simp only [Δ, permanent_eq_permRec]
  decide

theorem det_B4 : (Matrix.of B4).det = 128 := by
  rw [det_fin_three]; decide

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

theorem det_gB4 (h2 : (2 : F) ≠ 0) :
    (Matrix.of fun i j => ((gBlock B4 i j : ℤ) : F)).det ≠ 0 := by
  rw [det_gBlock, det_B4]
  have : ((128 : ℤ) : F) = 2 ^ 7 := by norm_num
  rw [this]
  exact pow_ne_zero _ (pow_ne_zero _ h2)

/-- Peeling three unit rows off a `6 × 6` permanent. -/
theorem perm_block6 {R : Type*} [CommRing R] (M : Matrix (Fin 6) (Fin 6) R)
    (h0 : ∀ j, M 0 j = if j = 0 then 1 else 0)
    (h1 : ∀ j : Fin 5, M 1 j.succ = if j = 0 then 1 else 0)
    (h2 : ∀ j : Fin 4, M 2 j.succ.succ = if j = 0 then 1 else 0) :
    M.permanent
      = (Matrix.of fun a b : Fin 3 => M a.succ.succ.succ b.succ.succ.succ).permanent := by
  rw [permanent_row_zero M h0, permanent_row_zero _ (fun j => h1 j),
    permanent_row_zero _ (fun j => h2 j)]
  rfl

/-- At a matching of size 3, the cubic coefficient `c3` does not vanish on a hyperplane. -/
theorem no_hyperplane (ℓ : Mn 6 F →ₗ[F] F)
    (h : ∀ y, ℓ y = 0 → c3 (Ind F (Pdiag (n := 6) 3)) y = 0) : False := by
  obtain ⟨Y, hY0, hYp⟩ := exists_perm3_ne (fun a b : Fin 3 =>
    ℓ (E ((a.succ.succ.succ : Fin 6), (b.succ.succ.succ : Fin 6))))
  let y : Mn 6 F := ∑ a : Fin 3, ∑ b : Fin 3, Y a b • E (a.succ.succ.succ, b.succ.succ.succ)
  have hℓ : ℓ y = 0 := by
    simp only [y, map_sum, map_smul, smul_eq_mul]
    rw [← hY0]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hc := h y hℓ
  have hne0 : ∀ x : Fin 3, (x.succ.succ.succ : Fin 6) ≠ 0 := by decide
  have hne1 : ∀ x : Fin 3, (x.succ.succ.succ : Fin 6) ≠ 1 := by decide
  have hne2 : ∀ x : Fin 3, (x.succ.succ.succ : Fin 6) ≠ 2 := by decide
  have hy0 : ∀ j : Fin 6, y 0 j = 0 := by
    intro j
    simp [y, Matrix.sum_apply, E_apply, hne0]
  have hy1 : ∀ j : Fin 6, y 1 j = 0 := by
    intro j
    simp [y, Matrix.sum_apply, E_apply, hne1]
  have hy2 : ∀ j : Fin 6, y 2 j = 0 := by
    intro j
    simp [y, Matrix.sum_apply, E_apply, hne2]
  have hyb : ∀ a b : Fin 3, y a.succ.succ.succ b.succ.succ.succ = Y a b := by
    intro a b
    simp only [y, Matrix.sum_apply, Matrix.smul_apply, E_apply, smul_eq_mul, Fin.succ_inj]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'; simp [hb']
    · simp
    · intro a' _ ha'; simp [ha']
    · simp
  have hI0 : ∀ j : Fin 6, Pdiag (n := 6) 3 ((0 : Fin 6), j) ↔ j = 0 := by decide
  have hI1 : ∀ j : Fin 5, Pdiag (n := 6) 3 ((1 : Fin 6), j.succ) ↔ j = 0 := by decide
  have hI2 : ∀ j : Fin 4, Pdiag (n := 6) 3 ((2 : Fin 6), j.succ.succ) ↔ j = 0 := by decide
  have hI11 : Pdiag (n := 6) 3 ((1 : Fin 6), (1 : Fin 6)) := by decide
  have hI22 : Pdiag (n := 6) 3 ((2 : Fin 6), (2 : Fin 6)) := by decide
  have hIb : ∀ a b : Fin 3,
      ¬Pdiag (n := 6) 3 ((a.succ.succ.succ : Fin 6), (b.succ.succ.succ : Fin 6)) := by
    decide
  have key : linePoly (Ind F (Pdiag (n := 6) 3)) y = X ^ 3 * C Y.permanent := by
    rw [linePoly, perm_block6]
    · have hm : (Matrix.of fun a b : Fin 3 =>
          (Matrix.of fun i j => C (Ind F (Pdiag (n := 6) 3) i j) + X * C (y i j) : Mn 6 F[X])
            a.succ.succ.succ b.succ.succ.succ) = (X : F[X]) • (Y.map C) := by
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
      · simp [Ind, hI11, hy1, hj]
      · simp [Ind, hI1, hy1, hj]
    · intro j
      by_cases hj : j = 0
      · simp [Ind, hI22, hy2, hj]
      · simp [Ind, hI2, hy2, hj]
  rw [c3, key, coeff_X_pow_mul', coeff_C] at hc
  simp at hc
  exact hYp hc

end Field

end Perm6
