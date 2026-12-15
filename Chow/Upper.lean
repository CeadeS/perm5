/-
Upper bound: `F_{r,5}` has a regular determinantal representation of size `4 r + 1`
(the representation of Ju, arXiv:2612.16495, Lemma 4.5).  Also the scaled lower bound and
the bound for algebraic branching programs.
-/
import PermN.ABP
import PermN.SymmUpper
import Chow.Main

open Matrix Finset Module PermN

namespace Chow

variable {F : Type*} [Field F] {r : ℕ}

/-- The row block: the first variable of every monomial, with sign. -/
def Bm (X : Fin r → Fin 5 → F) : Matrix Unit (Fin r × Fin 4) F :=
  Matrix.of fun _ q => if q.2 = 0 then -X q.1 0 else 0

/-- The column block: the last variable of every monomial. -/
def Cm (X : Fin r → Fin 5 → F) : Matrix (Fin r × Fin 4) Unit F :=
  Matrix.of fun q _ => if q.2 = 3 then X q.1 4 else 0

/-- The nilpotent block: the three middle variables of every monomial. -/
def Dm (X : Fin r → Fin 5 → F) : Matrix (Fin r × Fin 4) (Fin r × Fin 4) F :=
  Matrix.of fun q q' =>
    if q.1 = q'.1 ∧ q'.2.val = q.2.val + 1 then X q.1 q'.2.castSucc else 0

/-- The solution of `(1 - Dm X) * w = Cm X`. -/
def wm (X : Fin r → Fin 5 → F) : Matrix (Fin r × Fin 4) Unit F :=
  Matrix.of fun q _ => ∏ j : Fin 5, if q.2.val < j.val then X q.1 j else 1

theorem Dm_mul_wm (X : Fin r → Fin 5 → F) (i : Fin r) (k : Fin 4) (u : Unit) :
    (Dm X * wm X) (i, k) u
      = if k = 3 then 0 else ∏ j : Fin 5, if k.val < j.val then X i j else 1 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · fin_cases k <;>
      simp [Dm, wm, Fin.sum_univ_four, Fin.prod_univ_five] <;> ring
  · intro i' _ hi'
    apply Finset.sum_eq_zero
    intro k' _
    simp [Dm, Ne.symm hi']
  · simp

theorem one_sub_Dm_mul_wm (X : Fin r → Fin 5 → F) : (1 - Dm X) * wm X = Cm X := by
  ext ⟨i, k⟩ u
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Dm_mul_wm]
  fin_cases k <;> simp [wm, Cm, Fin.prod_univ_five]

theorem det_one_sub_Dm (X : Fin r → Fin 5 → F) : (1 - Dm X).det = 1 := by
  have htri : (1 - Dm X).BlockTriangular (fun q : Fin r × Fin 4 => q.2) := by
    intro q q' h
    have h1 : q ≠ q' := fun e => by rw [e] at h; exact lt_irrefl _ h
    have h' : q'.2 < q.2 := h
    have h2 : ¬ (q.1 = q'.1 ∧ q'.2.val = q.2.val + 1) := fun e => by
      have := Fin.lt_def.mp h'
      omega
    simp [Dm, Matrix.one_apply, h1, h2]
  rw [htri.det]
  apply Finset.prod_eq_one
  intro a _
  have : (1 - Dm X).toSquareBlock (fun q : Fin r × Fin 4 => q.2) a = 1 := by
    ext ⟨q, hq⟩ ⟨q', hq'⟩
    have h2 : ¬ (q.1 = q'.1 ∧ q'.2.val = q.2.val + 1) := fun e => by
      have h3 : q'.2 = q.2 := hq'.trans hq.symm
      have := congrArg Fin.val h3
      omega
    simp [Matrix.toSquareBlock_def, Dm, Matrix.one_apply, h2, Subtype.ext_iff]
  rw [this, Matrix.det_one]

theorem Bm_mul_wm (X : Fin r → Fin 5 → F) (u u' : Unit) :
    (Bm X * wm X) u u' = -chow5 X := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, chow5, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Bm, wm, Fin.sum_univ_four, Fin.prod_univ_five]
  ring

/-- The determinant of the block matrix is `F_{r,5}`. -/
theorem det_block (X : Fin r → Fin 5 → F) :
    (fromBlocks (0 : Matrix Unit Unit F) (Bm X) (Cm X) (1 - Dm X)).det = chow5 X := by
  have h := det_fromBlocks_mul_det (0 : Matrix Unit Unit F) (Bm X) (Cm X) (1 - Dm X)
  rw [det_one_sub_Dm, mul_one, mul_one, one_smul] at h
  have hadj : adjugate (1 - Dm X) * Cm X = wm X := by
    rw [← one_sub_Dm_mul_wm, ← Matrix.mul_assoc, Matrix.adjugate_mul, det_one_sub_Dm, one_smul,
      Matrix.one_mul]
  rw [h, Matrix.mul_assoc, hadj, det_unique, Matrix.sub_apply, Bm_mul_wm]
  simp

/-- The linear part of the block matrix. -/
def A₁J : (Fin r → Fin 5 → F) →ₗ[F]
    Matrix (Unit ⊕ Fin r × Fin 4) (Unit ⊕ Fin r × Fin 4) F where
  toFun X := fromBlocks 0 (Bm X) (Cm X) (-Dm X)
  map_add' X Y := by
    ext (u | q) (u' | q') <;> simp [Bm, Cm, Dm] <;> (try split_ifs) <;> (try simp) <;>
      (try ring)
  map_smul' s X := by
    ext (u | q) (u' | q') <;> simp [Bm, Cm, Dm]

theorem card_J : Fintype.card (Unit ⊕ Fin r × Fin 4) = 4 * r + 1 := by
  simp
  omega

/-- **Upper bound.** `F_{r,5}` has a regular determinantal representation of size
`4 r + 1`, over every field. -/
theorem rdc_chow5_le (F : Type*) [Field F] (r : ℕ) :
    ∃ (A₀ : Matrix (Fin (4 * r + 1)) (Fin (4 * r + 1)) F)
      (A₁ : (Fin r → Fin 5 → F) →ₗ[F] Matrix (Fin (4 * r + 1)) (Fin (4 * r + 1)) F),
      (∀ X, (A₀ + A₁ X).det = chow5 X) ∧ A₀.rank + 1 = 4 * r + 1 := by
  let e : (Unit ⊕ Fin r × Fin 4) ≃ Fin (4 * r + 1) := Fintype.equivFinOfCardEq card_J
  let A₀J : Matrix (Unit ⊕ Fin r × Fin 4) (Unit ⊕ Fin r × Fin 4) F := fromBlocks 0 0 0 1
  let A₀ : Matrix (Fin (4 * r + 1)) (Fin (4 * r + 1)) F := Matrix.reindex e e A₀J
  let A₁ : (Fin r → Fin 5 → F) →ₗ[F] Matrix (Fin (4 * r + 1)) (Fin (4 * r + 1)) F :=
    (Matrix.reindexLinearEquiv F F e e).toLinearMap.comp A₁J
  have hsum : ∀ X, A₀ + A₁ X
      = Matrix.reindex e e (fromBlocks (0 : Matrix Unit Unit F) (Bm X) (Cm X) (1 - Dm X)) := by
    intro X
    have : A₀J + A₁J X = fromBlocks (0 : Matrix Unit Unit F) (Bm X) (Cm X) (1 - Dm X) := by
      simp only [A₀J, A₁J, LinearMap.coe_mk, AddHom.coe_mk, fromBlocks_add, add_zero, zero_add,
        sub_eq_add_neg]
    rw [← this]
    ext i j
    rfl
  have hdet : ∀ X, (A₀ + A₁ X).det = chow5 X := fun X => by
    rw [hsum, Matrix.det_reindex_self, det_block]
  refine ⟨A₀, A₁, hdet, ?_⟩
  have hlt : A₀.rank < 4 * r + 1 := by
    apply rank_lt_of_det_eq_zero
    have := hdet 0
    rwa [map_zero, add_zero, chow5_zero] at this
  have hge : 4 * r ≤ A₀.rank := by
    have h1 : A₀.rank = A₀J.rank := Matrix.rank_reindex e e A₀J
    have h2 := rank_submatrix_le_gen A₀J (Sum.inr : Fin r × Fin 4 → _) Sum.inr
    have h3 : A₀J.submatrix (Sum.inr : Fin r × Fin 4 → _) Sum.inr = 1 := by
      ext q q'
      simp [A₀J]
    rw [h3, Matrix.rank_one] at h2
    simp only [Fintype.card_prod, Fintype.card_fin] at h2
    omega
  omega

/-- The lower bound for `det (A₀ + A₁ X) = c * F_{r,5}` with `c ≠ 0`. -/
theorem rdc_chow5_ge_scaled [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : (Fin r → Fin 5 → F) →ₗ[F] Matrix (Fin m) (Fin m) F)
    (c : F) (hc : c ≠ 0)
    (hdet : ∀ X, (A₀ + A₁ X).det = c * chow5 X) (hreg : A₀.rank + 1 = m) : 4 * r + 1 ≤ m := by
  have hm : 0 < m := by omega
  let i0 : Fin m := ⟨0, hm⟩
  let Dg : Matrix (Fin m) (Fin m) F := diagonal (fun i => if i = i0 then c⁻¹ else 1)
  have hD : Dg.det = c⁻¹ := by simp [Dg, det_diagonal]
  apply rdc_chow5_ge h2 (Dg * A₀) ((LinearMap.mulLeft F Dg).comp A₁)
  · intro X
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← mul_add, det_mul, hD, hdet, inv_mul_cancel_left₀ hc]
  · rw [rank_mul_eq_right_of_isUnit_det _ _ (by rw [hD]; exact (inv_ne_zero hc).isUnit)]
    exact hreg

/-- **Branching programs.** Every algebraic branching program that computes `F_{r,5}` has
at least `4 r + 2` vertices. -/
theorem abp_chow5_ge [Infinite F] (h2 : (2 : F) ≠ 0) {s : ℕ} (hs : 2 ≤ s)
    (P : ABP (Fin r → Fin 5 → F) F s) (heval : ∀ X, P.eval hs X = chow5 X) :
    4 * r + 2 ≤ s := by
  obtain ⟨m, A₀, A₁, rfl, hdet, hreg⟩ :=
    P.exists_regular_det hs (by rw [heval, chow5_zero])
  have := rdc_chow5_ge_scaled h2 A₀ A₁ ((-1) ^ m) (pow_ne_zero m (by simp))
    (fun X => by rw [hdet, heval]) hreg
  omega

/-- **Upper bound for symmetric representations.** `F_{r,5}` has a regular determinantal
representation by symmetric matrices of size `8 r + 1`, over every field with `2 ≠ 0`. -/
theorem rsdc_chow5_le {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (r : ℕ) :
    ∃ (A₀ : Matrix (Fin (8 * r + 1)) (Fin (8 * r + 1)) F)
      (A₁ : (Fin r → Fin 5 → F) →ₗ[F] Matrix (Fin (8 * r + 1)) (Fin (8 * r + 1)) F),
      A₀ᵀ = A₀ ∧ (∀ X, (A₁ X)ᵀ = A₁ X) ∧ (∀ X, (A₀ + A₁ X).det = chow5 X)
        ∧ A₀.rank + 1 = 8 * r + 1 := by
  have hsum : ∀ X : Fin r → Fin 5 → F,
      (fromBlocks 0 0 0 1 : Matrix (Unit ⊕ Fin r × Fin 4) (Unit ⊕ Fin r × Fin 4) F) + A₁J X
        = fromBlocks (0 : Matrix Unit Unit F) (Bm X) (Cm X) (1 - Dm X) := by
    intro X
    simp only [A₁J, LinearMap.coe_mk, AddHom.coe_mk, fromBlocks_add, add_zero, zero_add,
      sub_eq_add_neg]
  refine exists_symm_of_block (ι := Fin r × Fin 4) (n := 8 * r + 1) (by simp; omega) 2⁻¹
    (fromBlocks 0 0 0 1) A₁J chow5 (fun X => ?_) (fun X => ?_) chow5_zero
  · rw [hsum, toBlocks_fromBlocks₂₂, det_one_sub_Dm]
  · rw [hsum, det_block, mul_inv_cancel₀ h2, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Even.neg_one_pow ⟨r * 2, by ring⟩]
    ring

end Chow
