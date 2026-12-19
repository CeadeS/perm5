import PermN.DetHeight

/-!
# `sdc(det_2) = 5`

Every symmetric determinantal representation of the `2 × 2` determinant has size at least
`5`, and size `5` is attained, over every infinite field with `2 ≠ 0`.

Lower bound: every symmetric representation is regular (`regular_of_symm_rep`); in the
symmetric Schur normal form `det X = b(X) ⬝ᵥ M b(X)`, and since the polar form of `det_2`
is nondegenerate the linear map `b` is injective, so the size `h + 1` satisfies `h ≥ 4`.
-/

open Matrix

namespace PermN.Det2

variable {F : Type*} [Field F]

/-- The polar identity of `det_2`. -/
theorem det2_add (X Y : Mn 2 F) :
    (X + Y).det = X.det + Y.det +
      (X 0 0 * Y 1 1 + Y 0 0 * X 1 1 - X 0 1 * Y 1 0 - Y 0 1 * X 1 0) := by
  rw [det_fin_two, det_fin_two, det_fin_two]
  simp only [Matrix.add_apply]
  ring

/-- If `det (X + Y) = det Y` for all `Y`, then `X = 0`. -/
theorem eq_zero_of_det_add (X : Mn 2 F) (h : ∀ Y : Mn 2 F, (X + Y).det = Y.det) : X = 0 := by
  have hX : X.det = 0 := by simpa using h 0
  have key : ∀ Y : Mn 2 F,
      X 0 0 * Y 1 1 + Y 0 0 * X 1 1 - X 0 1 * Y 1 0 - Y 0 1 * X 1 0 = 0 := by
    intro Y
    have := h Y
    rw [det2_add, hX] at this
    linear_combination this
  have h00 := key (Matrix.single 1 1 1)
  have h11 := key (Matrix.single 0 0 1)
  have h01 := key (Matrix.single 1 0 1)
  have h10 := key (Matrix.single 0 1 1)
  simp at h00 h11 h01 h10
  ext i j
  fin_cases i <;> fin_cases j <;> simp_all

/-- **Lower bound:** every symmetric representation of `det_2` has size at least `5`. -/
theorem sdc_det2_ge [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : Mn 2 F →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ X, (A₁ X)ᵀ = A₁ X)
    (hdet : ∀ X, (A₀ + A₁ X).det = X.det) : 5 ≤ m := by
  have hreg := PermN.DetN.regular_of_symm_rep h2 le_rfl A₀ A₁ hsym₀ hsym₁ hdet
  obtain ⟨ι, _, _, hcard, S, M, hM, hinj, hcM, -⟩ :=
    symm_schur_normal_form (V := Mn 2 F) (d := 2) h2 le_rfl (det : Mn 2 F → F)
      (fun t X => by rw [det_smul, Fintype.card_fin]) A₀ A₁ hsym₀ hsym₁ hdet hreg
  have htop : ∀ X, S.b X ⬝ᵥ (M *ᵥ S.b X) = X.det := by
    intro X
    have := S.htop X
    rwa [Nat.sub_self, pow_zero, one_mulVec, hcM] at this
  have hb : Function.Injective S.b := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro X hX
    apply eq_zero_of_det_add
    intro Y
    rw [← htop, ← htop, map_add, hX, zero_add]
  have hle := LinearMap.finrank_le_finrank_of_injective hb
  rw [Module.finrank_matrix, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    Module.finrank_self] at hle
  omega

/-! ### The upper bound -/

/-- Border row `b = (x₀₀, x₀₁)`. -/
def b2 (X : Mn 2 F) : Matrix Unit (Fin 2) F := Matrix.of fun _ j => X 0 j
/-- Border column `c = (-x₁₁, x₁₀)`. -/
def c2 (X : Mn 2 F) : Matrix (Fin 2) Unit F := Matrix.of fun k _ => ![-X 1 1, X 1 0] k

def T2 : Mn 2 F →ₗ[F] Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) F where
  toFun X := fromBlocks 0 (b2 X) (c2 X) 0
  map_add' X Y := by
    ext (u | i) (u' | j) <;> simp [b2, c2]
    fin_cases i <;> simp; ring
  map_smul' s X := by
    ext (u | i) (u' | j) <;> simp [b2, c2]
    fin_cases i <;> simp

theorem T2_sum (X : Mn 2 F) :
    (fromBlocks 0 0 0 1 : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) F) + T2 X
      = fromBlocks 0 (b2 X) (c2 X) 1 := by
  simp [T2, fromBlocks_add]

theorem det_T2 (X : Mn 2 F) : (fromBlocks 0 (b2 X) (c2 X) 1 : Matrix (Unit ⊕ Fin 2) _ F).det
    = X.det := by
  rw [det_fromBlocks_one₂₂, det_unique]
  simp [b2, c2, Matrix.mul_apply, Fin.sum_univ_two, det_fin_two]
  ring

/-- **Upper bound.** `det_2` has a regular symmetric representation of size `5`. -/
theorem rsdc_det2_le (h2 : (2 : F) ≠ 0) :
    ∃ (A₀ : Matrix (Fin 5) (Fin 5) F) (A₁ : Mn 2 F →ₗ[F] Matrix (Fin 5) (Fin 5) F),
      A₀ᵀ = A₀ ∧ (∀ X, (A₁ X)ᵀ = A₁ X) ∧ (∀ X, (A₀ + A₁ X).det = X.det)
        ∧ A₀.rank + 1 = 5 := by
  refine exists_symm_of_block (ι := Fin 2) (n := 5) (by simp) 2⁻¹
    (fromBlocks 0 0 0 1) T2 (det : Mn 2 F → F) (fun X => ?_) (fun X => ?_) (by simp)
  · rw [T2_sum, toBlocks_fromBlocks₂₂, det_one]
  · rw [T2_sum, det_T2, mul_inv_cancel₀ h2]
    norm_num

/-- **`sdc(det_2) = 5`.** -/
theorem sdc_det2 [Infinite F] (h2 : (2 : F) ≠ 0) :
    (∃ (A₀ : Matrix (Fin 5) (Fin 5) F) (A₁ : Mn 2 F →ₗ[F] Matrix (Fin 5) (Fin 5) F),
      A₀ᵀ = A₀ ∧ (∀ X, (A₁ X)ᵀ = A₁ X) ∧ (∀ X, (A₀ + A₁ X).det = X.det)) ∧
    ∀ {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : Mn 2 F →ₗ[F] Matrix (Fin m) (Fin m) F),
      A₀ᵀ = A₀ → (∀ X, (A₁ X)ᵀ = A₁ X) → (∀ X, (A₀ + A₁ X).det = X.det) → 5 ≤ m := by
  refine ⟨?_, fun A₀ A₁ hsym₀ hsym₁ hdet => sdc_det2_ge h2 A₀ A₁ hsym₀ hsym₁ hdet⟩
  obtain ⟨A₀, A₁, h0, h1, hd, -⟩ := rsdc_det2_le h2
  exact ⟨A₀, A₁, h0, h1, hd⟩

end PermN.Det2
