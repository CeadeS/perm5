/-
The cubic coefficient of the 5×5 permanent at three 0/1 patterns, restricted to suitable
coordinate blocks, and the resulting contradictions in small codimension.
-/
import Perm5.Witness
import PermN.NoVanish

open Matrix Finset Polynomial Module PermN

set_option linter.unusedSectionVars false

noncomputable section

namespace Perm5

variable {F : Type*} [Field F]

theorem finrank_Mn5 : finrank F (Mn 5 F) = 25 := by
  simp [Module.finrank_matrix]

/-! ### A matching of size 2: the `3 × 3` permanent -/

/-- The lower right `3 × 3` block. -/
def blk3 : Mn 3 F →ₗ[F] Mn 5 F where
  toFun Y := ∑ a : Fin 3, ∑ b : Fin 3, Y a b • E (a.succ.succ, b.succ.succ)
  map_add' Y Y' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' s Y := by simp [Finset.smul_sum, smul_smul]

theorem c3_blk3 (Y : Mn 3 F) : c3 (Ind F (Pdiag (n := 5) 2)) (blk3 Y) = Y.permanent := by
  set y : Mn 5 F := blk3 Y with hy
  have hyd : y = ∑ a : Fin 3, ∑ b : Fin 3, Y a b • E (a.succ.succ, b.succ.succ) := rfl
  have hy0 : ∀ j : Fin 5, y 0 j = 0 := by
    intro j
    simp [hyd, Matrix.sum_apply, E_apply, Fin.succ_ne_zero]
  have hne1 : ∀ x : Fin 3, (x.succ.succ : Fin 5) ≠ 1 := by decide
  have hy1 : ∀ j : Fin 5, y 1 j = 0 := by
    intro j
    simp [hyd, Matrix.sum_apply, E_apply, hne1]
  have hyb : ∀ a b : Fin 3, y a.succ.succ b.succ.succ = Y a b := by
    intro a b
    simp only [hyd, Matrix.sum_apply, Matrix.smul_apply, E_apply, smul_eq_mul, Fin.succ_inj]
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
  rw [c3, key, coeff_X_pow_mul', coeff_C]
  simp

/-- At a matching of size 2, the cubic coefficient does not vanish in codimension 2. -/
theorem no_diag2 [Infinite F] (h : CodimData 2 (Ind F (Pdiag (n := 5) 2))) : False := by
  obtain ⟨Y, hd, hY⟩ := h
  have h1 := finrank_comap_ge (blk3 (F := F)) Y 2 (by rw [finrank_Mn5]; exact hd)
  have h2 : finrank F (Mn 3 F) = 9 := by simp [Module.finrank_matrix]
  exact no_codim2_perm3 (Y.comap blk3) (by omega)
    (fun y hy => by rw [← c3_blk3]; exact (hY _ hy).1)

/-! ### Two full rows: the form `T34` -/

/-- Rows `2, 3, 4` and columns `1, …, 4`. -/
def blk34 : ((Fin 4 → F) × (Fin 4 → F) × (Fin 4 → F)) →ₗ[F] Mn 5 F where
  toFun y := Matrix.of ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0],
    ![0, y.1 0, y.1 1, y.1 2, y.1 3], ![0, y.2.1 0, y.2.1 1, y.2.1 2, y.2.1 3],
    ![0, y.2.2 0, y.2.2 1, y.2.2 2, y.2.2 3]]
  map_add' y y' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_smul' s y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

theorem perm_blk34 (y : (Fin 4 → F) × (Fin 4 → F) × (Fin 4 → F)) (lam : F) :
    (Ind F PF34 + lam • blk34 y).permanent = lam ^ 3 * T34 y.1 y.2.1 y.2.2 := by
  obtain ⟨u, v, w⟩ := y
  have hM : Ind F PF34 + lam • blk34 (u, v, w) = Matrix.of ![![1, 0, 0, 0, 0],
      ![0, 1, 1, 1, 1], ![0, lam * u 0, lam * u 1, lam * u 2, lam * u 3],
      ![0, lam * v 0, lam * v 1, lam * v 2, lam * v 3],
      ![0, lam * w 0, lam * w 1, lam * w 2, lam * w 3]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ind, PF34, blk34]
  rw [hM, T34_expand]
  simp [permanent_succ, Fin.sum_univ_succ, Equiv.swap_apply_def]
  ring

theorem c3_blk34 [Infinite F] (y : (Fin 4 → F) × (Fin 4 → F) × (Fin 4 → F)) :
    c3 (Ind F PF34) (blk34 y) = T34 y.1 y.2.1 y.2.2 :=
  c3_eq_of_line _ _ 0 _ 0 0 0 (fun lam => by rw [perm_blk34]; ring)

/-- At the pattern `PF34`, the cubic coefficient does not vanish in codimension 3. -/
theorem no_F34 [Infinite F] (h2 : (2 : F) ≠ 0) (h : CodimData 3 (Ind F PF34)) : False := by
  obtain ⟨Y, hd, hY⟩ := h
  have h1 := finrank_comap_ge (blk34 (F := F)) Y 3 (by rw [finrank_Mn5]; exact hd)
  have h3 : finrank F ((Fin 4 → F) × (Fin 4 → F) × (Fin 4 → F)) = 12 := by
    simp [Module.finrank_prod]
  exact no_codim3_T34 h2 (Y.comap blk34) (by omega)
    (fun y hy => by rw [← c3_blk34]; exact (hY _ hy).1)

/-! ### Three rows and four columns: the form `D3` -/

/-- A 9-dimensional subspace of the kernel of the Hessian at `Pz6`. -/
def blk6 : (Fin 9 → F) →ₗ[F] Mn 5 F where
  toFun x := Matrix.of ![![0, 0, 0, 0, x 2], ![0, 0, 0, 0, x 5], ![0, 0, 0, 0, x 8],
    ![x 0, x 3, x 6, -(x 0 + x 3 + x 6), 0], ![x 1, x 4, x 7, -(x 1 + x 4 + x 7), 0]]
  map_add' x x' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' s x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

theorem perm_blk6 (x : Fin 9 → F) (lam : F) :
    (Ind F Pz6 + lam • blk6 x).permanent = lam ^ 3 * (-2 * D3 x) := by
  have hM : Ind F Pz6 + lam • blk6 x = Matrix.of ![![1, 0, 0, 1, lam * x 2],
      ![0, 1, 0, 1, lam * x 5], ![0, 0, 1, 1, lam * x 8],
      ![lam * x 0, lam * x 3, lam * x 6, lam * -(x 0 + x 3 + x 6), 0],
      ![lam * x 1, lam * x 4, lam * x 7, lam * -(x 1 + x 4 + x 7), 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ind, Pz6, blk6]
  rw [hM]
  simp [permanent_succ, Fin.sum_univ_succ, Equiv.swap_apply_def, D3]
  ring

theorem c3_blk6 [Infinite F] (x : Fin 9 → F) : c3 (Ind F Pz6) (blk6 x) = -2 * D3 x :=
  c3_eq_of_line _ _ 0 _ 0 0 0 (fun lam => by rw [perm_blk6]; ring)

/-- The four rows of the Hessian at `Pz6` that we use. -/
def tab6 : Fin 4 → Cell 5 → ℤ := fun i q =>
  if (i = 0 ∧ q = (4, 4)) ∨ (i = 1 ∧ q.1 = 3 ∧ q.2.val < 4) ∨ (i = 2 ∧ q.1 = 4 ∧ q.2.val < 4)
    ∨ (i = 3 ∧ q = (3, 4)) then 1 else 0

theorem wz6 : ∀ (i : Fin 4) (q : Cell 5),
    Δ (Pc4 i) (Δ q permanent) (Ind ℤ Pz6) = tab6 i q := by
  simp only [Δ, permanent_eq_permRec]
  decide

theorem hess_z6 (i : Fin 4) (y : Mn 5 F) :
    hessRow (Pc4 i) (Ind F Pz6) y = ∑ q : Cell 5, ((tab6 i q : ℤ) : F) * y q.1 q.2 := by
  simp only [hessRow]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Ind_map, ((isCast_permanent.diff q).diff (Pc4 i)) (Ind ℤ Pz6), wz6]

/-- Four rows of the Hessian at `Pz6`, as a linear map. -/
def Lam6 : Mn 5 F →ₗ[F] (Fin 4 → F) where
  toFun y i := hessRow (Pc4 i) (Ind F Pz6) y
  map_add' y y' := by funext i; exact hessRow_add _ _ _ _
  map_smul' s y := by funext i; exact hessRow_smul _ _ _ _

theorem Lam6_apply (y : Mn 5 F) : Lam6 y
    = ![y 4 4, y 3 0 + y 3 1 + y 3 2 + y 3 3, y 4 0 + y 4 1 + y 4 2 + y 4 3, y 3 4] := by
  funext i
  fin_cases i <;>
    simp [Lam6, hess_z6, tab6, Fintype.sum_prod_type, Fin.sum_univ_five]

theorem finrank_ker_Lam6 : finrank F (LinearMap.ker (Lam6 (F := F))) ≤ 21 := by
  have hsurj : LinearMap.range (Lam6 (F := F)) = ⊤ := by
    rw [eq_top_iff]
    rintro t -
    refine ⟨t 0 • E (4, 4) + t 1 • E (3, 0) + t 2 • E (4, 0) + t 3 • E (3, 4), ?_⟩
    rw [Lam6_apply]
    funext i
    fin_cases i <;> simp [E_apply]
  have r1 := LinearMap.finrank_range_add_finrank_ker (Lam6 (F := F))
  rw [hsurj, finrank_top, finrank_Mn5] at r1
  have r2 : finrank F (Fin 4 → F) = 4 := by simp
  omega

/-- At the pattern `Pz6`, the cubic coefficient does not vanish in codimension 5. -/
theorem no_z6 [Infinite F] (h2 : (2 : F) ≠ 0) (h : CodimData 5 (Ind F Pz6)) : False := by
  obtain ⟨Y, hd, hY⟩ := h
  have hYH : Y ≤ LinearMap.ker (Lam6 (F := F)) := by
    intro y hy
    rw [LinearMap.mem_ker]
    funext i
    exact (hY y hy).2 _
  have hblk : ∀ x : Fin 9 → F, blk6 x ∈ LinearMap.ker (Lam6 (F := F)) := by
    intro x
    rw [LinearMap.mem_ker, Lam6_apply]
    funext i
    fin_cases i <;> simp [blk6] <;> ring
  have h1 := finrank_comap_ge' (blk6 (F := F)) Y (LinearMap.ker (Lam6 (F := F))) 1 hYH hblk
    (by have := finrank_ker_Lam6 (F := F); omega)
  have h3 : finrank F (Fin 9 → F) = 9 := by simp
  refine no_hyperplane_D3 (Y.comap blk6) (by omega) (fun x hx => ?_)
  have h4 := (hY _ hx).1
  rw [c3_blk6] at h4
  have h5 : (-2 : F) ≠ 0 := neg_ne_zero.mpr h2
  exact (mul_eq_zero.mp h4).resolve_left h5

end Perm5

end
