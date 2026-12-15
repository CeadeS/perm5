/-
The normal form of a symmetric regular determinantal representation: Schur data with
`c = M b` and `D M = M Dᵀ` for a nonsingular diagonal matrix `M`.
-/
import PermN.SchurHom

open Matrix Module

namespace PermN

variable {F : Type*} [Field F]

/-- A symmetric matrix over a field with `2 ≠ 0` is congruent to a diagonal matrix. -/
theorem exists_congr_diag (h2 : (2 : F) ≠ 0) {m : ℕ} (A : Matrix (Fin m) (Fin m) F)
    (hA : Aᵀ = A) :
    ∃ (P : Matrix (Fin m) (Fin m) F) (d : Fin m → F), P.det ≠ 0 ∧ P * A * Pᵀ = diagonal d := by
  haveI : Invertible (2 : F) := invertibleOfNonzero h2
  have hsym : (Matrix.toBilin' A).IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr hA
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.mp hsym)
  have hfr : finrank F (Fin m → F) = m := by simp
  let v' : Basis (Fin m) F (Fin m → F) := v.reindex (finCongr hfr)
  let P : Matrix (Fin m) (Fin m) F := Matrix.of fun i j => v' i j
  have hentry : ∀ i j, (P * A * Pᵀ) i j = Matrix.toBilin' A (v' i) (v' j) := by
    intro i j
    rw [Matrix.toBilin'_apply', Matrix.mul_assoc]
    rfl
  refine ⟨P, fun i => Matrix.toBilin' A (v' i) (v' i), ?_, ?_⟩
  · have hPt : Pᵀ = (Pi.basisFun F (Fin m)).toMatrix v' := by
      ext i j
      simp [Basis.toMatrix_apply, P]
    have h1 := Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun F (Fin m)) v'
    rw [← hPt] at h1
    have := Matrix.det_ne_zero_of_right_inverse h1
    rwa [Matrix.det_transpose] at this
  · ext i j
    rw [hentry]
    by_cases hij : i = j
    · subst hij
      simp
    · rw [Matrix.diagonal_apply_ne _ hij]
      have : (finCongr hfr).symm i ≠ (finCongr hfr).symm j := fun e =>
        hij ((finCongr hfr).symm.injective e)
      simpa [v'] using hv this

/-- A symmetric matrix of corank one is congruent to a diagonal matrix with exactly one
zero on the diagonal. -/
theorem exists_symm_normal_form (h2 : (2 : F) ≠ 0) {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) F)
    (hA : A₀ᵀ = A₀) (h : A₀.rank + 1 = m) :
    ∃ (P : Matrix (Fin m) (Fin m) F) (i₀ : Fin m) (lam : Fin m → F), P.det ≠ 0 ∧
      lam i₀ = 0 ∧ (∀ i, i ≠ i₀ → lam i ≠ 0) ∧ P * A₀ * Pᵀ = diagonal lam := by
  classical
  obtain ⟨P, d, hP, hd⟩ := exists_congr_diag h2 A₀ hA
  have hrank : (diagonal d).rank = A₀.rank := by
    rw [← hd, rank_mul_eq_left_of_isUnit_det _ _
        (by rw [det_transpose]; exact isUnit_iff_ne_zero.mpr hP),
      rank_mul_eq_right_of_isUnit_det _ _ (isUnit_iff_ne_zero.mpr hP)]
  rw [rank_diagonal] at hrank
  have hcard : Fintype.card {i // d i = 0} = 1 := by
    have h1 := Fintype.card_subtype_compl (fun i => d i = 0)
    have h2' : Fintype.card {i // d i = 0} ≤ Fintype.card (Fin m) := Fintype.card_subtype_le _
    simp only [Fintype.card_fin] at h1 h2'
    have h3 : Fintype.card {i // ¬d i = 0} = A₀.rank := by
      rw [← hrank]
    omega
  obtain ⟨⟨i₀, hi₀⟩, huniq⟩ := Fintype.card_eq_one_iff.mp hcard
  exact ⟨P, i₀, d, hP, hi₀, fun i hi h0 => hi (congrArg Subtype.val (huniq ⟨i, h0⟩)), hd⟩

variable {V : Type*} [AddCommGroup V] [Module F V]

/-- **Normal form of a symmetric regular representation.** -/
theorem symm_schur_normal_form [Infinite F] (h2 : (2 : F) ≠ 0) {d : ℕ} (hd : 2 ≤ d)
    (f : V → F) (hhom : ∀ (t : F) (X : V), f (t • X) = t ^ d * f X) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : V →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ X, (A₁ X)ᵀ = A₁ X)
    (hdet : ∀ X : V, (A₀ + A₁ X).det = f X) (hreg : A₀.rank + 1 = m) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι), Fintype.card ι + 1 = m ∧
      ∃ (S : SchurDataV f d ι) (M : Matrix ι ι F), Mᵀ = M ∧ Function.Injective M.mulVec ∧
        (∀ y, S.c y = M *ᵥ S.b y) ∧ (∀ z, S.D z * M = M * (S.D z)ᵀ) := by
  obtain ⟨P, i₀, lam, hP, hlam0, hlam, hPA⟩ := exists_symm_normal_form h2 A₀ hsym₀ hreg
  set δ : Fin m → F := fun i => if i = i₀ then 1 else (lam i)⁻¹ with hδ
  have hδne : ∀ i, δ i ≠ 0 := by
    intro i
    simp only [hδ]
    split_ifs with hi
    · exact one_ne_zero
    · exact inv_ne_zero (hlam i hi)
  have hP' : (diagonal δ * P).det ≠ 0 := by
    rw [det_mul, det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hδne i) hP
  have hQ : Pᵀ.det ≠ 0 := by rwa [det_transpose]
  have hPQ : diagonal δ * P * A₀ * Pᵀ = diagonal (fun i => if i = i₀ then 0 else 1) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc P, hPA, diagonal_mul_diagonal]
    congr 1
    funext i
    simp only [hδ]
    split_ifs with hi
    · subst hi; simp [hlam0]
    · exact inv_mul_cancel₀ (hlam i hi)
  obtain ⟨S, hSb, hSc, hSD⟩ :=
    schur_data_of_normal_form hd f hhom A₀ A₁ hdet (diagonal δ * P) Pᵀ i₀ hP' hQ hPQ
  set κ : F := (diagonal δ * P).det * Pᵀ.det with hκ
  have hκne : κ ≠ 0 := mul_ne_zero hP' hQ
  -- the symmetric matrix `P * A₁ X * Pᵀ`
  have hT : ∀ X i j, (P * A₁ X * Pᵀ) i j = (P * A₁ X * Pᵀ) j i := by
    intro X i j
    have : (P * A₁ X * Pᵀ)ᵀ = P * A₁ X * Pᵀ := by
      rw [transpose_mul, transpose_mul, transpose_transpose, hsym₁, Matrix.mul_assoc]
    show _ = (P * A₁ X * Pᵀ)ᵀ i j
    exact (congrFun (congrFun this i) j).symm
  have hN : ∀ X i j, (diagonal δ * P * A₁ X * Pᵀ) i j = δ i * (P * A₁ X * Pᵀ) i j := by
    intro X i j
    rw [Matrix.mul_assoc (diagonal δ), Matrix.mul_assoc (diagonal δ), diagonal_mul]
  have hι : ∀ i : {i : Fin m // ¬i = i₀}, δ i.1 = (lam i.1)⁻¹ := fun i => by
    simp only [hδ, if_neg i.2]
  have hδ0 : δ i₀ = 1 := by simp [hδ]
  refine ⟨_, inferInstance, inferInstance, card_compl_singleton i₀, S,
    diagonal (fun i : {i : Fin m // ¬i = i₀} => -κ * (lam i.1)⁻¹), diagonal_transpose _, ?_,
    ?_, ?_⟩
  · intro x y hxy
    funext i
    have := congrFun hxy i
    rw [mulVec_diagonal, mulVec_diagonal] at this
    exact mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr hκne) (inv_ne_zero (hlam i.1 i.2))) this
  · intro y
    funext i
    rw [mulVec_diagonal, hSc, hSb, hN, hN, hι, hδ0, hT y i₀ i.1]
    field_simp
  · intro z
    ext i j
    rw [mul_diagonal, diagonal_mul, transpose_apply, hSD, hSD, hN, hN, hι, hι, hT z j.1 i.1]
    ring

end PermN
