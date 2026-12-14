/-
The cubic coefficient of the 6×6 permanent at two 0/1 patterns, restricted to suitable
coordinate blocks, the resulting contradictions in small codimension, and further
kernel-checked Hessian witnesses.
-/
import Perm6.Witness
import PermN.NoVanish

open Matrix Finset Polynomial Module PermN

set_option linter.unusedSectionVars false

noncomputable section

namespace Perm6

variable {F : Type*} [Field F]

theorem finrank_Mn6 : finrank F (Mn 6 F) = 36 := by
  simp [Module.finrank_matrix]

/-! ### A matching of size 3: the `3 × 3` permanent -/

/-- The lower right `3 × 3` block. -/
def blk3 : Mn 3 F →ₗ[F] Mn 6 F where
  toFun Y := ∑ a : Fin 3, ∑ b : Fin 3, Y a b • E (a.succ.succ.succ, b.succ.succ.succ)
  map_add' Y Y' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' s Y := by simp [Finset.smul_sum, smul_smul]

theorem c3_blk3 (Y : Mn 3 F) : c3 (Ind F (Pdiag (n := 6) 3)) (blk3 Y) = Y.permanent := by
  set y : Mn 6 F := blk3 Y with hy
  have hyd : y = ∑ a : Fin 3, ∑ b : Fin 3, Y a b • E (a.succ.succ.succ, b.succ.succ.succ) := rfl
  have hne0 : ∀ x : Fin 3, (x.succ.succ.succ : Fin 6) ≠ 0 := by decide
  have hne1 : ∀ x : Fin 3, (x.succ.succ.succ : Fin 6) ≠ 1 := by decide
  have hne2 : ∀ x : Fin 3, (x.succ.succ.succ : Fin 6) ≠ 2 := by decide
  have hy0 : ∀ j : Fin 6, y 0 j = 0 := by
    intro j
    simp [hyd, Matrix.sum_apply, E_apply, hne0]
  have hy1 : ∀ j : Fin 6, y 1 j = 0 := by
    intro j
    simp [hyd, Matrix.sum_apply, E_apply, hne1]
  have hy2 : ∀ j : Fin 6, y 2 j = 0 := by
    intro j
    simp [hyd, Matrix.sum_apply, E_apply, hne2]
  have hyb : ∀ a b : Fin 3, y a.succ.succ.succ b.succ.succ.succ = Y a b := by
    intro a b
    simp only [hyd, Matrix.sum_apply, Matrix.smul_apply, E_apply, smul_eq_mul, Fin.succ_inj]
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
  rw [c3, key, coeff_X_pow_mul', coeff_C]
  simp

/-- At a matching of size 3, the cubic coefficient does not vanish in codimension 2. -/
theorem no_diag3 [Infinite F] (h : CodimData 2 (Ind F (Pdiag (n := 6) 3))) : False := by
  obtain ⟨Y, hd, hY⟩ := h
  have h1 := finrank_comap_ge (blk3 (F := F)) Y 2 (by rw [finrank_Mn6]; exact hd)
  have h2 : finrank F (Mn 3 F) = 9 := by simp [Module.finrank_matrix]
  exact no_codim2_perm3 (Y.comap blk3) (by omega)
    (fun y hy => by rw [← c3_blk3]; exact (hY _ hy).1)

/-! ### Three full rows: the form `T34` -/

/-- Rows `3, 4, 5` and columns `2, …, 5`. -/
def blk34 : ((Fin 4 → F) × (Fin 4 → F) × (Fin 4 → F)) →ₗ[F] Mn 6 F where
  toFun y := Matrix.of ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0],
    ![0, 0, y.1 0, y.1 1, y.1 2, y.1 3], ![0, 0, y.2.1 0, y.2.1 1, y.2.1 2, y.2.1 3],
    ![0, 0, y.2.2 0, y.2.2 1, y.2.2 2, y.2.2 3]]
  map_add' y y' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_smul' s y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

theorem perm_blk34 (y : (Fin 4 → F) × (Fin 4 → F) × (Fin 4 → F)) (lam : F) :
    (Ind F PF34 + lam • blk34 y).permanent = lam ^ 3 * T34 y.1 y.2.1 y.2.2 := by
  obtain ⟨u, v, w⟩ := y
  have hM : Ind F PF34 + lam • blk34 (u, v, w) = Matrix.of ![![1, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 1, 1],
      ![0, 0, lam * u 0, lam * u 1, lam * u 2, lam * u 3],
      ![0, 0, lam * v 0, lam * v 1, lam * v 2, lam * v 3],
      ![0, 0, lam * w 0, lam * w 1, lam * w 2, lam * w 3]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ind, PF34, blk34]
  rw [hM, permanent_row_zero _ (by intro j; fin_cases j <;> simp),
    permanent_row_zero _ (by intro j; fin_cases j <;> simp),
    perm4_ones _ (by intro j; fin_cases j <;> simp), T34_expand, T34_expand]
  simp
  ring

theorem c3_blk34 [Infinite F] (y : (Fin 4 → F) × (Fin 4 → F) × (Fin 4 → F)) :
    c3 (Ind F PF34) (blk34 y) = T34 y.1 y.2.1 y.2.2 :=
  c3_eq_of_line _ _ 0 _ 0 0 0 (fun lam => by rw [perm_blk34]; ring)

/-- At the pattern `PF34`, the cubic coefficient does not vanish in codimension 3. -/
theorem no_F34 [Infinite F] (h2 : (2 : F) ≠ 0) (h : CodimData 3 (Ind F PF34)) : False := by
  obtain ⟨Y, hd, hY⟩ := h
  have h1 := finrank_comap_ge (blk34 (F := F)) Y 3 (by rw [finrank_Mn6]; exact hd)
  have h3 : finrank F ((Fin 4 → F) × (Fin 4 → F) × (Fin 4 → F)) = 12 := by
    simp [Module.finrank_prod]
  exact no_codim3_T34 h2 (Y.comap blk34) (by omega)
    (fun y hy => by rw [← c3_blk34]; exact (hY _ hy).1)

/-! ### Hessian witnesses of rank 8 and 6 -/

/-- Cells in rows 4 and 5, columns `2, 5, 3, 4`. -/
def Pc8 : Fin 4 ⊕ Fin 4 → Cell 6 :=
  Sum.elim (fun a => (4, (![2, 5, 3, 4] : Fin 4 → Fin 6) a))
    (fun a => (5, (![2, 5, 3, 4] : Fin 4 → Fin 6) a))
/-- Cells in rows 5 and 4, columns `2, 5, 3, 4`. -/
def Qc8 : Fin 4 ⊕ Fin 4 → Cell 6 :=
  Sum.elim (fun a => (5, (![2, 5, 3, 4] : Fin 4 → Fin 6) a))
    (fun a => (4, (![2, 5, 3, 4] : Fin 4 → Fin 6) a))
/-- Cells in rows 4 and 5, columns `0, 4, 5`. -/
def Pc61 : Fin 3 ⊕ Fin 3 → Cell 6 :=
  Sum.elim (fun a => (4, (![0, 4, 5] : Fin 3 → Fin 6) a))
    (fun a => (5, (![0, 4, 5] : Fin 3 → Fin 6) a))
/-- Cells in rows 5 and 4, columns `0, 4, 5`. -/
def Qc61 : Fin 3 ⊕ Fin 3 → Cell 6 :=
  Sum.elim (fun a => (5, (![0, 4, 5] : Fin 3 → Fin 6) a))
    (fun a => (4, (![0, 4, 5] : Fin 3 → Fin 6) a))

/-- The `4 × 4` block of the rank-8 witness. -/
def B8 : Fin 4 → Fin 4 → ℤ := fun a b =>
  (![![0, 2, 1, 1], ![2, 0, 1, 1], ![1, 1, 0, 1], ![1, 1, 1, 0]] : Fin 4 → Fin 4 → ℤ) a b
/-- `J - I` of size 3. -/
def B1 : Fin 3 → Fin 3 → ℤ := fun a b => if a = b then 0 else 1

theorem w8R : ∀ i j : Fin 4 ⊕ Fin 4,
    Δ (Pc8 i) (Δ (Qc8 j) permanent) (Ind ℤ R8) = gBlock B8 i j := by
  simp only [Δ, permanent_eq_permRec]
  decide

theorem w8C : ∀ i j : Fin 4 ⊕ Fin 4,
    Δ (swapC Pc8 i) (Δ (swapC Qc8 j) permanent) (Ind ℤ (PT R8)) = gBlock B8 i j := by
  simp only [Δ, permanent_eq_permRec]
  decide

theorem w61R : ∀ i j : Fin 3 ⊕ Fin 3,
    Δ (Pc61 i) (Δ (Qc61 j) permanent) (Ind ℤ MK61) = gBlock B1 i j := by
  simp only [Δ, permanent_eq_permRec]
  decide

theorem w61C : ∀ i j : Fin 3 ⊕ Fin 3,
    Δ (swapC Pc61 i) (Δ (swapC Qc61 j) permanent) (Ind ℤ (PT MK61)) = gBlock B1 i j := by
  simp only [Δ, permanent_eq_permRec]
  decide

theorem det_B8 : (Matrix.of B8).det = -4 := by
  rw [det_succ_row_zero]
  simp only [Fin.sum_univ_succ, det_fin_three]
  decide

theorem det_B1 : (Matrix.of B1).det = 2 := by
  rw [det_fin_three]; decide

theorem det_gB8 (h2 : (2 : F) ≠ 0) :
    (Matrix.of fun i j => ((gBlock B8 i j : ℤ) : F)).det ≠ 0 := by
  rw [det_gBlock, det_B8]
  have : ((-4 : ℤ) : F) = -(2 ^ 2) := by norm_num
  rw [this]
  exact pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero _ h2))

theorem det_gB1 (h2 : (2 : F) ≠ 0) :
    (Matrix.of fun i j => ((gBlock B1 i j : ℤ) : F)).det ≠ 0 := by
  rw [det_gBlock, det_B1]
  exact pow_ne_zero _ (by exact_mod_cast h2)

end Perm6

end
