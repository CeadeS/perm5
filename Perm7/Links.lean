/-
Kernel-checked witnesses for the 7×7 permanent, the cubic coefficient at two 0/1 patterns
restricted to coordinate blocks, and the resulting contradictions in small codimension.
-/
import Perm7.Combinatorics
import PermN.NoVanish

open Matrix Finset Polynomial Module PermN

set_option linter.unusedSectionVars false

noncomputable section

namespace Perm7

/-- Transposition of a list of cells. -/
def swapC {κ : Type} (f : κ → Cell 7) : κ → Cell 7 := fun i => ((f i).2, (f i).1)

/-- Row cells for the rank-4 witness. -/
def Pc4 : Fin 4 → Cell 7 := ![(5, 5), (6, 6), (5, 6), (6, 5)]
/-- Column cells for the rank-4 witness. -/
def Qc4 : Fin 4 → Cell 7 := ![(6, 6), (5, 5), (6, 5), (5, 6)]
/-- Gram matrix of the rank-4 witness: the identity. -/
def g4 : Fin 4 → Fin 4 → ℤ := fun i j => if i = j then 1 else 0
/-- Cells in rows 5 and 6, columns `0, 5, 6`. -/
def Pc71 : Fin 3 ⊕ Fin 3 → Cell 7 :=
  Sum.elim (fun a => (5, (![0, 5, 6] : Fin 3 → Fin 7) a))
    (fun a => (6, (![0, 5, 6] : Fin 3 → Fin 7) a))
/-- Cells in rows 6 and 5, columns `0, 5, 6`. -/
def Qc71 : Fin 3 ⊕ Fin 3 → Cell 7 :=
  Sum.elim (fun a => (6, (![0, 5, 6] : Fin 3 → Fin 7) a))
    (fun a => (5, (![0, 5, 6] : Fin 3 → Fin 7) a))
/-- `J - I` of size 3. -/
def B1 : Fin 3 → Fin 3 → ℤ := fun a b => if a = b then 0 else 1

set_option maxRecDepth 100000 in
theorem w6 : Δ (6, 6) permanent (Ind ℤ (Pdiag (n := 7) 6)) = 1 := by
  simp only [Δ, permanent_eq_permRec]
  decide

theorem w5 : ∀ i j : Fin 4,
    Δ (Pc4 i) (Δ (Qc4 j) permanent) (Ind ℤ (Pdiag (n := 7) 5)) = g4 i j := by
  simp only [Δ, permanent_eq_permRec]
  decide

theorem w71R : ∀ i j : Fin 3 ⊕ Fin 3,
    Δ (Pc71 i) (Δ (Qc71 j) permanent) (Ind ℤ MK71) = gBlock B1 i j := by
  simp only [Δ, permanent_eq_permRec]
  decide

theorem w71C : ∀ i j : Fin 3 ⊕ Fin 3,
    Δ (swapC Pc71 i) (Δ (swapC Qc71 j) permanent) (Ind ℤ (PT MK71)) = gBlock B1 i j := by
  simp only [Δ, permanent_eq_permRec]
  decide

theorem det_B1 : (Matrix.of B1).det = 2 := by
  rw [det_fin_three]; decide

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

theorem finrank_Mn7 : finrank F (Mn 7 F) = 49 := by
  simp [Module.finrank_matrix]

/-! ### A matching of size 4: the `3 × 3` permanent -/

/-- Peeling four unit rows off a `7 × 7` permanent. -/
theorem perm_block7 {R : Type*} [CommRing R] (M : Matrix (Fin 7) (Fin 7) R)
    (h0 : ∀ j, M 0 j = if j = 0 then 1 else 0)
    (h1 : ∀ j : Fin 6, M 1 j.succ = if j = 0 then 1 else 0)
    (h2 : ∀ j : Fin 5, M 2 j.succ.succ = if j = 0 then 1 else 0)
    (h3 : ∀ j : Fin 4, M 3 j.succ.succ.succ = if j = 0 then 1 else 0) :
    M.permanent = (Matrix.of fun a b : Fin 3 =>
      M a.succ.succ.succ.succ b.succ.succ.succ.succ).permanent := by
  rw [permanent_row_zero M h0, permanent_row_zero _ (fun j => h1 j),
    permanent_row_zero _ (fun j => h2 j), permanent_row_zero _ (fun j => h3 j)]
  rfl

/-- The lower right `3 × 3` block. -/
def blk3 : Mn 3 F →ₗ[F] Mn 7 F where
  toFun Y := ∑ a : Fin 3, ∑ b : Fin 3,
    Y a b • E (a.succ.succ.succ.succ, b.succ.succ.succ.succ)
  map_add' Y Y' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' s Y := by simp [Finset.smul_sum, smul_smul]

theorem c3_blk3 (Y : Mn 3 F) : c3 (Ind F (Pdiag (n := 7) 4)) (blk3 Y) = Y.permanent := by
  set y : Mn 7 F := blk3 Y with hy
  have hyd : y = ∑ a : Fin 3, ∑ b : Fin 3,
      Y a b • E (a.succ.succ.succ.succ, b.succ.succ.succ.succ) := rfl
  have hne0 : ∀ x : Fin 3, (x.succ.succ.succ.succ : Fin 7) ≠ 0 := by decide
  have hne1 : ∀ x : Fin 3, (x.succ.succ.succ.succ : Fin 7) ≠ 1 := by decide
  have hne2 : ∀ x : Fin 3, (x.succ.succ.succ.succ : Fin 7) ≠ 2 := by decide
  have hne3 : ∀ x : Fin 3, (x.succ.succ.succ.succ : Fin 7) ≠ 3 := by decide
  have hy0 : ∀ j : Fin 7, y 0 j = 0 := by
    intro j
    simp [hyd, Matrix.sum_apply, E_apply, hne0]
  have hy1 : ∀ j : Fin 7, y 1 j = 0 := by
    intro j
    simp [hyd, Matrix.sum_apply, E_apply, hne1]
  have hy2 : ∀ j : Fin 7, y 2 j = 0 := by
    intro j
    simp [hyd, Matrix.sum_apply, E_apply, hne2]
  have hy3 : ∀ j : Fin 7, y 3 j = 0 := by
    intro j
    simp [hyd, Matrix.sum_apply, E_apply, hne3]
  have hyb : ∀ a b : Fin 3, y a.succ.succ.succ.succ b.succ.succ.succ.succ = Y a b := by
    intro a b
    simp only [hyd, Matrix.sum_apply, Matrix.smul_apply, E_apply, smul_eq_mul, Fin.succ_inj]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'; simp [hb']
    · simp
    · intro a' _ ha'; simp [ha']
    · simp
  have hI0 : ∀ j : Fin 7, Pdiag (n := 7) 4 ((0 : Fin 7), j) ↔ j = 0 := by decide
  have hI1 : ∀ j : Fin 6, Pdiag (n := 7) 4 ((1 : Fin 7), j.succ) ↔ j = 0 := by decide
  have hI2 : ∀ j : Fin 5, Pdiag (n := 7) 4 ((2 : Fin 7), j.succ.succ) ↔ j = 0 := by decide
  have hI3 : ∀ j : Fin 4, Pdiag (n := 7) 4 ((3 : Fin 7), j.succ.succ.succ) ↔ j = 0 := by
    decide
  have hI11 : Pdiag (n := 7) 4 ((1 : Fin 7), (1 : Fin 7)) := by decide
  have hI22 : Pdiag (n := 7) 4 ((2 : Fin 7), (2 : Fin 7)) := by decide
  have hI33 : Pdiag (n := 7) 4 ((3 : Fin 7), (3 : Fin 7)) := by decide
  have hIb : ∀ a b : Fin 3, ¬Pdiag (n := 7) 4
      ((a.succ.succ.succ.succ : Fin 7), (b.succ.succ.succ.succ : Fin 7)) := by
    decide
  have key : linePoly (Ind F (Pdiag (n := 7) 4)) y = X ^ 3 * C Y.permanent := by
    rw [linePoly, perm_block7]
    · have hm : (Matrix.of fun a b : Fin 3 =>
          (Matrix.of fun i j => C (Ind F (Pdiag (n := 7) 4) i j) + X * C (y i j) : Mn 7 F[X])
            a.succ.succ.succ.succ b.succ.succ.succ.succ) = (X : F[X]) • (Y.map C) := by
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
    · intro j
      by_cases hj : j = 0
      · simp [Ind, hI33, hy3, hj]
      · simp [Ind, hI3, hy3, hj]
  rw [c3, key, coeff_X_pow_mul', coeff_C]
  simp

/-- At a matching of size 4, the cubic coefficient does not vanish in codimension 2. -/
theorem no_diag4 [Infinite F] (h : CodimData 2 (Ind F (Pdiag (n := 7) 4))) : False := by
  obtain ⟨Y, hd, hY⟩ := h
  have h1 := finrank_comap_ge (blk3 (F := F)) Y 2 (by rw [finrank_Mn7]; exact hd)
  have h2 : finrank F (Mn 3 F) = 9 := by simp [Module.finrank_matrix]
  exact no_codim2_perm3 (Y.comap blk3) (by omega)
    (fun y hy => by rw [← c3_blk3]; exact (hY _ hy).1)

/-! ### Four full rows: the form `T34` -/

/-- Rows `4, 5, 6` and columns `3, …, 6`. -/
def blk34 : ((Fin 4 → F) × (Fin 4 → F) × (Fin 4 → F)) →ₗ[F] Mn 7 F where
  toFun y := Matrix.of ![![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, y.1 0, y.1 1, y.1 2, y.1 3], ![0, 0, 0, y.2.1 0, y.2.1 1, y.2.1 2, y.2.1 3],
    ![0, 0, 0, y.2.2 0, y.2.2 1, y.2.2 2, y.2.2 3]]
  map_add' y y' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_smul' s y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

theorem perm_blk34 (y : (Fin 4 → F) × (Fin 4 → F) × (Fin 4 → F)) (lam : F) :
    (Ind F PF34 + lam • blk34 y).permanent = lam ^ 3 * T34 y.1 y.2.1 y.2.2 := by
  obtain ⟨u, v, w⟩ := y
  have hM : Ind F PF34 + lam • blk34 (u, v, w) = Matrix.of ![![1, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 1, 1, 1],
      ![0, 0, 0, lam * u 0, lam * u 1, lam * u 2, lam * u 3],
      ![0, 0, 0, lam * v 0, lam * v 1, lam * v 2, lam * v 3],
      ![0, 0, 0, lam * w 0, lam * w 1, lam * w 2, lam * w 3]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ind, PF34, blk34]
  rw [hM, permanent_row_zero _ (by intro j; fin_cases j <;> simp),
    permanent_row_zero _ (by intro j; fin_cases j <;> simp),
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
  have h1 := finrank_comap_ge (blk34 (F := F)) Y 3 (by rw [finrank_Mn7]; exact hd)
  have h3 : finrank F ((Fin 4 → F) × (Fin 4 → F) × (Fin 4 → F)) = 12 := by
    simp [Module.finrank_prod]
  exact no_codim3_T34 h2 (Y.comap blk34) (by omega)
    (fun y hy => by rw [← c3_blk34]; exact (hY _ hy).1)

end Perm7

end
