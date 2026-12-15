/-
Algebraic branching programs.

An algebraic branching program with `s` vertices in topological order (source `0`,
sink `s - 1`) and affine edge labels computes the sum over all paths from the source to
the sink of the products of the labels.  If the computed function vanishes at `0`, the
program yields a regular determinantal representation of size `s - 1` of that function,
up to the sign `(-1) ^ (s - 1)`.
-/
import PermN.Basic

open Matrix Finset Module

namespace PermN

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

/-- An algebraic branching program with `s` vertices `0, …, s - 1` in topological order.
The label of the edge `i → j` at the point `X` is `L₀ i j + L₁ X i j`; there are only
edges `i → j` with `i < j`. -/
structure ABP (V F : Type*) [Field F] [AddCommGroup V] [Module F V] (s : ℕ) where
  /-- constant parts of the edge labels -/
  L₀ : Matrix (Fin s) (Fin s) F
  /-- linear parts of the edge labels -/
  L₁ : V →ₗ[F] Matrix (Fin s) (Fin s) F
  hstrict₀ : ∀ i j : Fin s, j ≤ i → L₀ i j = 0
  hstrict₁ : ∀ (X : V) (i j : Fin s), j ≤ i → L₁ X i j = 0

namespace ABP

variable {s : ℕ}

/-- The matrix of edge labels at the point `X`. -/
def mat (P : ABP V F s) (X : V) : Matrix (Fin s) (Fin s) F := P.L₀ + P.L₁ X

/-- The function that the program computes: the entry (source, sink) of
`∑ k < s, (mat X) ^ k`.  The entry `(i, j)` of `(mat X) ^ k` is the sum over all paths
of length `k` from `i` to `j` of the products of the labels. -/
def eval (P : ABP V F s) (hs : 2 ≤ s) (X : V) : F :=
  (∑ k ∈ range s, P.mat X ^ k) ⟨0, by omega⟩ ⟨s - 1, by omega⟩

theorem mat_strict (P : ABP V F s) (X : V) (i j : Fin s) (h : j ≤ i) : P.mat X i j = 0 := by
  simp [mat, P.hstrict₀ i j h, P.hstrict₁ X i j h]

end ABP

/-- Powers of a strictly upper triangular matrix: the entry `(i, j)` of `M ^ k` is zero
unless `i + k ≤ j`. -/
theorem strictUpper_pow_apply {s : ℕ} (M : Matrix (Fin s) (Fin s) F)
    (hM : ∀ i j : Fin s, j ≤ i → M i j = 0) (k : ℕ) (i j : Fin s)
    (h : j.val < i.val + k) : (M ^ k) i j = 0 := by
  induction k generalizing j with
  | zero =>
    have hne : i ≠ j := fun e => by subst e; omega
    simp [hne]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : l.val < i.val + k
    · rw [ih l hl, zero_mul]
    · rw [hM l j (by rw [Fin.le_def]; omega), mul_zero]

/-- A strictly upper triangular `s × s` matrix is nilpotent of index at most `s`. -/
theorem strictUpper_pow_eq_zero {s : ℕ} (M : Matrix (Fin s) (Fin s) F)
    (hM : ∀ i j : Fin s, j ≤ i → M i j = 0) : M ^ s = 0 := by
  ext i j
  exact strictUpper_pow_apply M hM s i j (by have := j.isLt; omega)

/-- `1 - M` has determinant `1` when `M` is strictly upper triangular. -/
theorem det_one_sub_strictUpper {s : ℕ} (M : Matrix (Fin s) (Fin s) F)
    (hM : ∀ i j : Fin s, j ≤ i → M i j = 0) : (1 - M).det = 1 := by
  have htri : (1 - M).BlockTriangular id := by
    intro i j hij
    have hji : j < i := hij
    simp [hM i j hji.le, hji.ne']
  rw [Matrix.det_of_isUpperTriangular htri]
  simp [hM _ _ le_rfl]

/-- A square matrix with determinant `0` does not have full rank. -/
theorem rank_lt_of_det_eq_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) F) (h : A.det = 0) :
    A.rank < m := by
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hker : 0 < finrank F (LinearMap.ker A.mulVecLin) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    exact ⟨⟨v, by simpa [LinearMap.mem_ker] using hAv⟩, fun e => hv (congrArg Subtype.val e)⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  have : A.rank = finrank F (LinearMap.range A.mulVecLin) := rfl
  omega

/-- The rank of a submatrix is at most the rank of the matrix. -/
theorem rank_submatrix_le' {m k : ℕ} (A : Matrix (Fin m) (Fin m) F)
    (f g : Fin k → Fin m) : (A.submatrix f g).rank ≤ A.rank := by
  have e : A.submatrix f g
      = (1 : Matrix (Fin m) (Fin m) F).submatrix f id * A
        * (1 : Matrix (Fin m) (Fin m) F).submatrix id g := by
    ext p q
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [e]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

namespace ABP

variable {m : ℕ}

/-- The constant part of the determinantal representation: delete the last row and the
first column of `1 - L₀`. -/
def detA₀ (P : ABP V F (m + 1)) : Matrix (Fin m) (Fin m) F :=
  (1 - P.L₀).submatrix Fin.castSucc Fin.succ

/-- The linear part of the determinantal representation. -/
def detA₁ (P : ABP V F (m + 1)) : V →ₗ[F] Matrix (Fin m) (Fin m) F where
  toFun X := (-P.L₁ X).submatrix Fin.castSucc Fin.succ
  map_add' X Y := by ext i j; simp [add_comm]
  map_smul' t X := by ext i j; simp

theorem detA_eq (P : ABP V F (m + 1)) (X : V) :
    P.detA₀ + P.detA₁ X = (1 - P.mat X).submatrix Fin.castSucc Fin.succ := by
  ext i j
  simp [detA₀, detA₁, mat]
  ring

/-- The sum of the powers of the label matrix is the adjugate of `1 - mat X`. -/
theorem sum_pow_eq_adjugate (P : ABP V F (m + 1)) (X : V) :
    ∑ k ∈ range (m + 1), P.mat X ^ k = (1 - P.mat X).adjugate := by
  have hM := P.mat_strict X
  have h1 : (1 - P.mat X) * ∑ k ∈ range (m + 1), P.mat X ^ k = 1 := by
    rw [mul_neg_geom_sum, strictUpper_pow_eq_zero _ hM, sub_zero]
  have h2 : (1 - P.mat X).adjugate * (1 - P.mat X) = 1 := by
    rw [Matrix.adjugate_mul, det_one_sub_strictUpper _ hM, one_smul]
  calc ∑ k ∈ range (m + 1), P.mat X ^ k
      = (1 - P.mat X).adjugate * ((1 - P.mat X) * ∑ k ∈ range (m + 1), P.mat X ^ k) := by
        rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
    _ = (1 - P.mat X).adjugate := by rw [h1, Matrix.mul_one]

/-- The determinant of the representation is the computed function, up to a sign. -/
theorem det_detA (P : ABP V F (m + 1)) (hs : 2 ≤ m + 1) (X : V) :
    (P.detA₀ + P.detA₁ X).det = (-1) ^ m * P.eval hs X := by
  have he : P.eval hs X = (1 - P.mat X).adjugate 0 (Fin.last m) := by
    rw [← sum_pow_eq_adjugate]
    rfl
  rw [he, Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last, Fin.succAbove_zero,
    detA_eq]
  simp only [Fin.val_last, Fin.val_zero, add_zero]
  rw [← mul_assoc, ← mul_pow]
  simp

/-- The representation is regular when the computed function vanishes at `0`. -/
theorem rank_detA₀ (P : ABP V F (m + 1)) (hs : 2 ≤ m + 1) (h0 : P.eval hs 0 = 0) :
    P.detA₀.rank + 1 = m := by
  have hdet : P.detA₀.det = 0 := by
    have := P.det_detA hs 0
    rwa [map_zero, add_zero, h0, mul_zero] at this
  have hlt := rank_lt_of_det_eq_zero _ hdet
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hB : (P.detA₀.submatrix Fin.succ Fin.castSucc).det = 1 := by
    have e : P.detA₀.submatrix Fin.succ Fin.castSucc
        = 1 - P.L₀.submatrix (fun p : Fin k => p.succ.castSucc) (fun q => q.castSucc.succ) := by
      ext p q
      by_cases hpq : p = q
      · subst hpq
        simp [detA₀]
      · have : ¬ (p.val = q.val) := fun e => hpq (Fin.ext e)
        simp [detA₀, Fin.ext_iff, hpq, this]
    rw [e]
    apply det_one_sub_strictUpper
    intro i j hij
    apply P.hstrict₀
    rw [Fin.le_def] at hij ⊢
    simpa using hij
  have hk : (P.detA₀.submatrix Fin.succ Fin.castSucc).rank = k := by
    have := Matrix.rank_of_isUnit _
      ((Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hB]; exact isUnit_one))
    simpa using this
  have hle := rank_submatrix_le' P.detA₀ Fin.succ Fin.castSucc
  omega

end ABP

/-- **From a branching program to a regular determinantal representation.**
A program with `s ≥ 2` vertices whose function `f` vanishes at `0` gives a regular
determinantal representation of size `s - 1` of `(-1) ^ (s - 1) * f`. -/
theorem ABP.exists_regular_det {s : ℕ} (hs : 2 ≤ s) (P : ABP V F s)
    (h0 : P.eval hs 0 = 0) :
    ∃ (m : ℕ) (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : V →ₗ[F] Matrix (Fin m) (Fin m) F),
      s = m + 1 ∧ (∀ X, (A₀ + A₁ X).det = (-1) ^ m * P.eval hs X) ∧ A₀.rank + 1 = m := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  exact ⟨m, P.detA₀, P.detA₁, rfl, fun X => P.det_detA hs X, P.rank_detA₀ hs h0⟩

end PermN
