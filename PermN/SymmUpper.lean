/-
Symmetric determinantal representations from a block normal form.

If `T = [[a, b], [c, N]]` with `det N = 1`, then the symmetric matrix
`[[2 g a, g b, cᵀ], [g bᵀ, 0, Nᵀ], [c, N, 0]]` of size `2 |ι| + 1` has determinant
`(-1) ^ |ι| * 2 g * det T`.  Hence an algebraic branching program with `h + 2` vertices
gives a symmetric regular determinantal representation of size `2 h + 1`.
-/
import PermN.ABP
import PermN.Schur

open Matrix Module

namespace PermN

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The rank of a submatrix is at most the rank of the matrix. -/
theorem rank_submatrix_le_gen {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m]
    (A : Matrix m m F) (f g : k → m) : (A.submatrix f g).rank ≤ A.rank := by
  have e : A.submatrix f g
      = (1 : Matrix m m F).submatrix f id * A * (1 : Matrix m m F).submatrix id g := by
    ext p q
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [e]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- The block matrix `[[0, Nᵀ], [N, 0]]`. -/
def antiBlock (N : Matrix ι ι F) : Matrix (ι ⊕ ι) (ι ⊕ ι) F := fromBlocks 0 Nᵀ N 0

theorem antiBlock_mul_inv (N : Matrix ι ι F) (hN : N.det = 1) :
    antiBlock N * fromBlocks 0 (adjugate N) (adjugate N)ᵀ 0 = 1 := by
  have h1 : N * adjugate N = 1 := by rw [mul_adjugate, hN, one_smul]
  have h2 : adjugate N * N = 1 := by rw [adjugate_mul, hN, one_smul]
  rw [antiBlock, fromBlocks_multiply]
  simp [← transpose_mul, h1, h2]

theorem det_antiBlock (N : Matrix ι ι F) (hN : N.det = 1) :
    (antiBlock N).det = (-1) ^ Fintype.card ι := by
  have h1 : N * adjugate N = 1 := by rw [mul_adjugate, hN, one_smul]
  have h2 : adjugate N * N = 1 := by rw [adjugate_mul, hN, one_smul]
  have hdi : (adjugate N).det = 1 := by
    have := congrArg det h1
    rwa [det_mul, hN, one_mul, det_one] at this
  let O : Matrix ι ι F := 0
  let I : Matrix ι ι F := 1
  have e1 : antiBlock N * fromBlocks (adjugate N) O O (adjugate N)ᵀ
      = fromBlocks O I I O := by
    rw [antiBlock, fromBlocks_multiply]
    simp [O, I, ← transpose_mul, h1, h2]
  have e2 : fromBlocks O I I O * fromBlocks I I O I = fromBlocks O I I I := by
    rw [fromBlocks_multiply]
    simp [O, I]
  have d1 : (fromBlocks (adjugate N) O O (adjugate N)ᵀ).det = 1 := by
    rw [det_fromBlocks_zero₂₁, det_transpose, hdi, mul_one]
  have d2 : (fromBlocks I I O I).det = 1 := by
    rw [det_fromBlocks_zero₂₁]
    simp [I]
  have d3 : (fromBlocks O I I I).det = (-1) ^ Fintype.card ι := by
    show (fromBlocks O I I (1 : Matrix ι ι F)).det = _
    rw [det_fromBlocks_one₂₂]
    simp [O, I, det_neg]
  have s1 := congrArg det e1
  have s2 := congrArg det e2
  rw [det_mul, d1, mul_one] at s1
  rw [det_mul, d2, mul_one] at s2
  rw [s1, s2, d3]

/-- The symmetric matrix `[[2 g a, g b, cᵀ], [g bᵀ, 0, Nᵀ], [c, N, 0]]` of `T = [[a, b], [c, N]]`. -/
def symOf (g : F) (T : Matrix (Unit ⊕ ι) (Unit ⊕ ι) F) :
    Matrix (Unit ⊕ (ι ⊕ ι)) (Unit ⊕ (ι ⊕ ι)) F :=
  fromBlocks ((2 * g) • T.toBlocks₁₁) (fromCols (g • T.toBlocks₁₂) T.toBlocks₂₁ᵀ)
    (fromRows (g • T.toBlocks₁₂ᵀ) T.toBlocks₂₁) (antiBlock T.toBlocks₂₂)

theorem symOf_transpose (g : F) (T : Matrix (Unit ⊕ ι) (Unit ⊕ ι) F) :
    (symOf g T)ᵀ = symOf g T := by
  ext (u | i | i) (u' | j | j) <;> simp [symOf, antiBlock, fromBlocks_transpose]

/-- `symOf` as a linear map. -/
def symOfL (g : F) :
    Matrix (Unit ⊕ ι) (Unit ⊕ ι) F →ₗ[F] Matrix (Unit ⊕ (ι ⊕ ι)) (Unit ⊕ (ι ⊕ ι)) F where
  toFun T := symOf g T
  map_add' T T' := by
    ext (u | i | i) (u' | j | j) <;>
      simp [symOf, antiBlock, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, mul_add]
  map_smul' s T := by
    ext (u | i | i) (u' | j | j) <;>
      simp [symOf, antiBlock, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂] <;> ring

theorem symOfL_apply (g : F) (T : Matrix (Unit ⊕ ι) (Unit ⊕ ι) F) : symOfL g T = symOf g T := rfl

/-- **The determinant of the symmetric matrix.** -/
theorem det_symOf (g : F) (T : Matrix (Unit ⊕ ι) (Unit ⊕ ι) F) (hN : T.toBlocks₂₂.det = 1) :
    (symOf g T).det = (-1) ^ Fintype.card ι * (2 * g) * T.det := by
  have hNN : T.toBlocks₂₂ * adjugate T.toBlocks₂₂ = 1 := by rw [mul_adjugate, hN, one_smul]
  -- the determinant of `T`
  have hT : T.det = T.toBlocks₁₁ default default
      - (T.toBlocks₁₂ * adjugate T.toBlocks₂₂ * T.toBlocks₂₁) default default := by
    have h := det_fromBlocks_mul_det T.toBlocks₁₁ T.toBlocks₁₂ T.toBlocks₂₁ T.toBlocks₂₂
    rw [fromBlocks_toBlocks, hN, mul_one, mul_one, one_smul] at h
    rw [h, det_unique]
    rfl
  -- the determinant of the symmetric matrix
  have hWW := antiBlock_mul_inv T.toBlocks₂₂ hN
  have hdW := det_antiBlock T.toBlocks₂₂ hN
  have hdW0 : (antiBlock T.toBlocks₂₂).det ≠ 0 := by rw [hdW]; exact pow_ne_zero _ (by simp)
  have hadj : adjugate (antiBlock T.toBlocks₂₂) = (antiBlock T.toBlocks₂₂).det
      • fromBlocks 0 (adjugate T.toBlocks₂₂) (adjugate T.toBlocks₂₂)ᵀ 0 := by
    calc adjugate (antiBlock T.toBlocks₂₂)
        = adjugate (antiBlock T.toBlocks₂₂) * (antiBlock T.toBlocks₂₂
          * fromBlocks 0 (adjugate T.toBlocks₂₂) (adjugate T.toBlocks₂₂)ᵀ 0) := by
          rw [hWW, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have h := det_fromBlocks_mul_det ((2 * g) • T.toBlocks₁₁)
    (fromCols (g • T.toBlocks₁₂) T.toBlocks₂₁ᵀ) (fromRows (g • T.toBlocks₁₂ᵀ) T.toBlocks₂₁)
    (antiBlock T.toBlocks₂₂)
  have h' := mul_right_cancel₀ hdW0 h
  have hmul : fromCols (g • T.toBlocks₁₂) T.toBlocks₂₁ᵀ
      * fromBlocks 0 (adjugate T.toBlocks₂₂) (adjugate T.toBlocks₂₂)ᵀ 0
      * fromRows (g • T.toBlocks₁₂ᵀ) T.toBlocks₂₁
      = g • (T.toBlocks₁₂ * adjugate T.toBlocks₂₂ * T.toBlocks₂₁)ᵀ
        + g • (T.toBlocks₁₂ * adjugate T.toBlocks₂₂ * T.toBlocks₂₁) := by
    rw [fromCols_mul_fromBlocks, fromCols_mul_fromRows]
    simp only [Matrix.mul_zero, zero_add, add_zero, Matrix.smul_mul, Matrix.mul_smul,
      transpose_mul, Matrix.mul_assoc]
  rw [symOf, h', hadj, Matrix.mul_smul, Matrix.smul_mul, hmul, det_unique, hdW, hT]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    smul_eq_mul]
  ring

variable {V : Type*} [AddCommGroup V] [Module F V]

/-- A family `T₀ + T₁ X = [[a, b], [c, N]]` with `det N = 1` gives a symmetric regular
determinantal representation of `(-1) ^ |ι| * 2 g * det (T₀ + T₁ X)` of size `2 |ι| + 1`. -/
theorem exists_symm_of_block {n : ℕ} (hn : Fintype.card (Unit ⊕ (ι ⊕ ι)) = n) (g : F)
    (T₀ : Matrix (Unit ⊕ ι) (Unit ⊕ ι) F) (T₁ : V →ₗ[F] Matrix (Unit ⊕ ι) (Unit ⊕ ι) F)
    (f : V → F) (hdetN : ∀ X, (T₀ + T₁ X).toBlocks₂₂.det = 1)
    (hdet : ∀ X, (-1) ^ Fintype.card ι * (2 * g) * (T₀ + T₁ X).det = f X) (hf0 : f 0 = 0) :
    ∃ (A₀ : Matrix (Fin n) (Fin n) F) (A₁ : V →ₗ[F] Matrix (Fin n) (Fin n) F),
      A₀ᵀ = A₀ ∧ (∀ X, (A₁ X)ᵀ = A₁ X) ∧ (∀ X, (A₀ + A₁ X).det = f X) ∧ A₀.rank + 1 = n := by
  let e : (Unit ⊕ (ι ⊕ ι)) ≃ Fin n := Fintype.equivFinOfCardEq hn
  let A₀ : Matrix (Fin n) (Fin n) F := Matrix.reindex e e (symOf g T₀)
  let A₁ : V →ₗ[F] Matrix (Fin n) (Fin n) F :=
    (Matrix.reindexLinearEquiv F F e e).toLinearMap.comp ((symOfL g).comp T₁)
  have hA₁ : ∀ X, A₁ X = Matrix.reindex e e (symOf g (T₁ X)) := fun X => rfl
  have hsum : ∀ X, A₀ + A₁ X = Matrix.reindex e e (symOf g (T₀ + T₁ X)) := by
    intro X
    rw [hA₁, ← symOfL_apply g (T₀ + T₁ X), map_add]
    ext i j
    rfl
  have hdetA : ∀ X, (A₀ + A₁ X).det = f X := fun X => by
    rw [hsum, Matrix.det_reindex_self, det_symOf g _ (hdetN X), hdet]
  have hN0 : T₀.toBlocks₂₂.det = 1 := by
    have := hdetN 0
    rwa [map_zero, add_zero] at this
  refine ⟨A₀, A₁, ?_, fun X => ?_, hdetA, ?_⟩
  · show (Matrix.reindex e e (symOf g T₀))ᵀ = Matrix.reindex e e (symOf g T₀)
    rw [Matrix.transpose_reindex, symOf_transpose]
  · rw [hA₁, Matrix.transpose_reindex, symOf_transpose]
  · have hlt : A₀.rank < n := by
      apply rank_lt_of_det_eq_zero
      have := hdetA 0
      rwa [map_zero, add_zero, hf0] at this
    have hge : Fintype.card (ι ⊕ ι) ≤ A₀.rank := by
      have h1 : A₀.rank = (symOf g T₀).rank := Matrix.rank_reindex e e _
      have h2 := rank_submatrix_le_gen (symOf g T₀) (Sum.inr : ι ⊕ ι → _) Sum.inr
      have h3 : (symOf g T₀).submatrix (Sum.inr : ι ⊕ ι → _) Sum.inr
          = antiBlock T₀.toBlocks₂₂ := by
        ext p q
        simp [symOf]
      have h4 : (antiBlock T₀.toBlocks₂₂).rank = Fintype.card (ι ⊕ ι) := by
        apply Matrix.rank_of_isUnit
        rw [Matrix.isUnit_iff_isUnit_det, det_antiBlock _ hN0]
        exact (pow_ne_zero _ (by simp)).isUnit
      rw [h3, h4] at h2
      omega
    have hc : Fintype.card (Unit ⊕ (ι ⊕ ι)) = 1 + Fintype.card (ι ⊕ ι) := by
      rw [Fintype.card_sum, Fintype.card_unit]
    omega

/-! ### Branching programs -/

/-- The determinant of a submatrix along two bijections is the determinant up to a sign. -/
theorem det_submatrix_equiv_sign {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] (e₁ e₂ : n ≃ m) :
    ∃ σ : F, (σ = 1 ∨ σ = -1) ∧ ∀ A : Matrix m m F, (A.submatrix e₁ e₂).det = σ * A.det := by
  let π : Equiv.Perm n := e₁.trans e₂.symm
  refine ⟨((Equiv.Perm.sign π : ℤˣ) : ℤ), ?_, fun A => ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  · have : A.submatrix e₁ e₂ = (A.submatrix e₂ e₂).submatrix π id := by
      ext i j
      simp [π]
    rw [this, det_permute, det_submatrix_equiv_self]

/-- Rows: the first row, then the others. -/
def rowEquiv (h : ℕ) : Unit ⊕ Fin h ≃ Fin (h + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (Sum.inl ()) Sum.inr
  left_inv := by rintro (u | i) <;> simp
  right_inv := by intro i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- Columns: the last column, then the others. -/
def colEquiv (h : ℕ) : Unit ⊕ Fin h ≃ Fin (h + 1) where
  toFun := Sum.elim (fun _ => Fin.last h) Fin.castSucc
  invFun := Fin.lastCases (Sum.inl ()) Sum.inr
  left_inv := by rintro (u | i) <;> simp
  right_inv := by intro i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

/-- The inner block of `1 - M` for a strictly upper triangular matrix `M`. -/
theorem det_inner {k : ℕ} (M : Matrix (Fin (k + 2)) (Fin (k + 2)) F)
    (hM : ∀ i j : Fin (k + 2), j ≤ i → M i j = 0) :
    (((1 - M).submatrix Fin.castSucc Fin.succ).submatrix Fin.succ Fin.castSucc).det = 1 := by
  have e : ((1 - M).submatrix Fin.castSucc Fin.succ).submatrix Fin.succ Fin.castSucc
      = 1 - M.submatrix (fun p : Fin k => p.succ.castSucc) (fun q => q.castSucc.succ) := by
    ext p q
    by_cases hpq : p = q
    · subst hpq
      simp
    · have : ¬ (p.val = q.val) := fun e => hpq (Fin.ext e)
      simp [Matrix.one_apply, Fin.ext_iff, hpq, this]
  rw [e]
  apply det_one_sub_strictUpper
  intro i j hij
  apply hM
  rw [Fin.le_def] at hij ⊢
  simpa using hij

/-- **From a branching program to a symmetric representation.** A program with `h + 2`
vertices whose function vanishes at `0` gives a symmetric regular determinantal
representation of size `2 h + 1` of that function. -/
theorem ABP.exists_regular_symm_det (h2 : (2 : F) ≠ 0) {h : ℕ} (P : ABP V F (h + 2))
    (hs : 2 ≤ h + 2) (h0 : P.eval hs 0 = 0) :
    ∃ (A₀ : Matrix (Fin (2 * h + 1)) (Fin (2 * h + 1)) F)
      (A₁ : V →ₗ[F] Matrix (Fin (2 * h + 1)) (Fin (2 * h + 1)) F),
      A₀ᵀ = A₀ ∧ (∀ X, (A₁ X)ᵀ = A₁ X) ∧ (∀ X, (A₀ + A₁ X).det = P.eval hs X)
        ∧ A₀.rank + 1 = 2 * h + 1 := by
  obtain ⟨σ, hσ, hσdet⟩ := det_submatrix_equiv_sign (F := F) (rowEquiv h) (colEquiv h)
  let T₀ : Matrix (Unit ⊕ Fin h) (Unit ⊕ Fin h) F :=
    P.detA₀.submatrix (rowEquiv h) (colEquiv h)
  let T₁ : V →ₗ[F] Matrix (Unit ⊕ Fin h) (Unit ⊕ Fin h) F :=
    (Matrix.reindexLinearEquiv F F (rowEquiv h).symm (colEquiv h).symm).toLinearMap.comp P.detA₁
  have hT : ∀ X, T₀ + T₁ X = (P.detA₀ + P.detA₁ X).submatrix (rowEquiv h) (colEquiv h) := by
    intro X
    ext i j
    rfl
  have hg : (2 : F) * (-σ * 2⁻¹) = -σ := by field_simp
  have hpm : ((-1 : F) ^ h) * ((-1) ^ h) = 1 := by rw [← mul_pow]; simp
  refine exists_symm_of_block (ι := Fin h) (n := 2 * h + 1) (by simp; omega) (-σ * 2⁻¹)
    T₀ T₁ (P.eval hs) (fun X => ?_) (fun X => ?_) h0
  · rw [hT]
    have : ((P.detA₀ + P.detA₁ X).submatrix (rowEquiv h) (colEquiv h)).toBlocks₂₂
        = (P.detA₀ + P.detA₁ X).submatrix Fin.succ Fin.castSucc := by
      ext i j
      simp [toBlocks₂₂, rowEquiv, colEquiv]
    rw [this, P.detA_eq]
    exact det_inner _ (P.mat_strict X)
  · rw [hT, hσdet, P.det_detA hs X, hg, Fintype.card_fin, pow_succ]
    rcases hσ with rfl | rfl
    · linear_combination (P.eval hs X) * hpm
    · linear_combination (P.eval hs X) * hpm

end PermN
