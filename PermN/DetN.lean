/-
The `n × n` determinant: symmetric determinantal complexity.

* `rsdc_det_ge`: for `n ≥ 3`, every regular symmetric determinantal representation of `det_n`
  over an infinite field with `2 ≠ 0` has size at least `4 n + 1`.
* `rsdc_det3_le`: `det_3` has a regular symmetric determinantal representation of size `13`.

Proof of the lower bound.  In the symmetric normal form `c = M b`, and `b y ⬝ c y = 0`
(degree `n ≥ 3`), so the range of `y ↦ (b y, c y)` is totally isotropic and has dimension at
most `h / 2`.  On `K = ker b ∩ ker c` all first differences of `det` vanish, so by torus
degeneration the pivot cells of `K` contain no matching of size `n - 1`; hence
`dim K ≤ n (n - 2)` and `h ≥ 2 (n² - n (n - 2)) = 4 n`.
-/
import PermN.General
import PermN.Symm
import PermN.SymmSchur
import PermN.SymmUpper
import PermN.NoVanish

open Matrix Module Polynomial Finset

set_option linter.unusedSectionVars false

noncomputable section

namespace PermN.DetN

open PermN

/-! ### The determinant is a good function -/

section Good

variable {n : ℕ} {R : Type*} [CommRing R]

theorem add_smul_E (z : Mn n R) (p : Cell n) (s : R) :
    z + s • (E p : Mn n R) = z.updateRow p.1 (z p.1 + s • Pi.single p.2 1) := by
  ext i j
  by_cases hi : i = p.1
  · subst hi
    by_cases hj : j = p.2
    · subst hj; simp [E_apply]
    · simp [E_apply, hj, Ne.symm hj]
  · simp [E_apply, updateRow_ne hi, Ne.symm hi]

theorem affEntry_det : AffEntry (det : Mn n R → R) := by
  intro p z s
  have key : ∀ u : R, det (z + u • (E p : Mn n R))
      = det z + u * det (z.updateRow p.1 (Pi.single p.2 1)) := by
    intro u
    rw [add_smul_E, det_updateRow_add, det_updateRow_smul, updateRow_eq_self]
  have h1 : det (z + (E p : Mn n R)) = det z + det (z.updateRow p.1 (Pi.single p.2 1)) := by
    simpa using key 1
  simp only [Δ]
  rw [key s, h1]
  ring

theorem τ_eq_mul (t : R) (z : Mn n R) :
    τ t z = diagonal (fun i : Fin n => t ^ (i : ℕ)) * z
      * diagonal (fun j : Fin n => t ^ (n * (j : ℕ))) := by
  ext i j
  simp only [τ_apply, wt, diagonal_mul, mul_diagonal, pow_add]
  ring

theorem hom_det : Hom 0 (Wn n) (det : Mn n R → R) := by
  intro t z
  show t ^ 0 * det (τ t z) = t ^ Wn n * det z
  rw [τ_eq_mul, det_mul, det_mul, det_diagonal, det_diagonal, prod_pow_eq_pow_sum,
    prod_pow_eq_pow_sum, Wn, ← Finset.mul_sum, pow_add]
  ring

theorem det_mem' : (det : Mn n R → R) ∈ polyAlg n R := by
  have h := det_mem (n := n) (R := R) (fun i j => coord (i, j)) (fun i j => coord_mem _)
  have e : (fun z : Mn n R => det (Matrix.of fun i j => coord (i, j) z)) = det := by
    funext z
    rfl
  rwa [e] at h

theorem good_det : Good 0 (Wn n) (det : Mn n R → R) :=
  ⟨det_mem', affEntry_det, hom_det⟩

end Good

/-! ### First differences vanish on the endpoint kernel -/

section Grad

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
  (b c : Mn n F →ₗ[F] (ι → F)) (D : Mn n F →ₗ[F] Matrix ι ι F)
  {z : Mn n F} (hbz : b z = 0) (hcz : c z = 0) {r : ℕ}
  (htop : ∀ y : Mn n F, tri (b y) (D y ^ (r + 1)) (c y) = y.det)

include hbz hcz htop in
theorem grad_zero_det [Infinite F] (p : Cell n) : Δ p (det : Mn n F → F) z = 0 := by
  obtain ⟨R, hR⟩ := line_expand b c D hbz hcz (r + 1) (E p)
  have hl : ∀ lam : F, det (z + lam • (E p : Mn n F)) = lam ^ 2 *
      (tri (b (E p)) (D z ^ (r + 1)) (c (E p))
        + lam * tri (b (E p)) (S1 (D z) (D (E p)) (r + 1)) (c (E p))
        + lam ^ 2 * R.eval lam) := fun lam => (htop _).symm.trans (hR lam)
  obtain ⟨-, h1, -⟩ := coeffs_low (det z) (Δ p det z) 0 _ _ R
    (fun x => by rw [← hl x, affEntry_det p z x]; ring)
  exact h1

end Grad

/-! ### Subspaces on which the first differences of `det` vanish -/

section Dim

variable {F : Type*} [Field F]

theorem Ind_diag_add_E {n : ℕ} (hn : 1 ≤ n) :
    (Ind F (Pdiag (n := n) (n - 1)) : Mn n F) + E (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  simp only [Nat.add_sub_cancel] at *
  by_cases h1 : (i : ℕ) = j <;> by_cases h2 : (i : ℕ) < k <;>
    simp [Ind, Pdiag, E_apply, Matrix.one_apply, Fin.ext_iff, h1, h2, Nat.add_sub_cancel] <;>
    (try split_ifs) <;> first | omega | (exfalso; omega) | norm_num

theorem det_Ind_diag {n : ℕ} (hn : 1 ≤ n) : (Ind F (Pdiag (n := n) (n - 1)) : Mn n F).det = 0 :=
  Matrix.det_eq_zero_of_row_eq_zero ⟨n - 1, by omega⟩ fun j => by
    simp [Ind, Pdiag]

/-- **A linear space of matrices of rank at most `n - 2`** (detected by the first differences
of `det`) has dimension at most `n (n - 2)`. -/
theorem finrank_le_of_grad_zero [Infinite F] {n : ℕ} (hn : 2 ≤ n) (K : Submodule F (Mn n F))
    (hK : ∀ z ∈ K, ∀ p : Cell n, Δ p (det : Mn n F → F) z = 0) :
    finrank F K ≤ (n - 2) * n := by
  classical
  have hc := finrank_le_card_pivots K
  by_contra hlt
  push Not at hlt
  obtain ⟨ρ, γ, hemb⟩ := emb_diag (pivots K) (n - 1) (by omega) (by
    have e : n - 1 - 1 = n - 2 := by omega
    rw [e]; omega)
  obtain ⟨coef, hcoef⟩ := z0_span (F := F) ρ γ (Pdiag (n - 1)) (pivots K) hemb
  set l : Fin n := ⟨n - 1, by omega⟩ with hl
  have hg := (good_det (R := F) (n := n)).diff (ρ l, γ l)
  have h := torus K hg.poly hg.hom (fun z hz => hK z hz _) coef
  rw [← hcoef] at h
  obtain ⟨σ, hσ, hσdet⟩ := det_submatrix_equiv_sign (F := F) ρ γ
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hsub := Δ_submatrix ρ γ (g := (det : Mn n F → F)) (g' := fun z => σ * det z)
    (fun z => hσdet z) (l, l) (z0 ρ γ (Pdiag (n - 1)))
  rw [z0_submatrix] at hsub
  have hrhs : Δ (ρ l, γ l) (fun z : Mn n F => σ * det z) (z0 ρ γ (Pdiag (n - 1))) = 0 := by
    simp only [Δ] at h ⊢
    rw [← mul_sub, h, mul_zero]
  rw [hrhs] at hsub
  simp only [Δ] at hsub
  rw [Ind_diag_add_E (by omega), det_one, det_Ind_diag (by omega)] at hsub
  simp at hsub

end Dim

/-! ### The lower bound -/

section Main

variable {F : Type*} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem card_ge [Infinite F] (h2 : (2 : F) ≠ 0) {n : ℕ} (hn : 3 ≤ n)
    (S : SchurDataV (det : Mn n F → F) n ι) (M : Matrix ι ι F) (hM : Mᵀ = M)
    (hinj : Function.Injective M.mulVec) (hcM : ∀ y, S.c y = M *ᵥ S.b y) :
    4 * n ≤ Fintype.card ι := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 3 := ⟨n - 3, by omega⟩
  have htop : ∀ y : Mn (r + 3) F, tri (S.b y) (S.D y ^ (r + 1)) (S.c y) = y.det :=
    fun y => S.htop y
  set K : Submodule F (Mn (r + 3) F) := LinearMap.ker S.b ⊓ LinearMap.ker S.c with hKdef
  have hK : finrank F K ≤ (r + 3 - 2) * (r + 3) :=
    finrank_le_of_grad_zero (by omega) K fun z hz p =>
      grad_zero_det S.b S.c S.D (LinearMap.mem_ker.mp (Submodule.mem_inf.mp hz).1)
        (LinearMap.mem_ker.mp (Submodule.mem_inf.mp hz).2) htop p
  have hQ0 : ∀ y, S.b y ⬝ᵥ S.c y = 0 := fun y => by
    simpa using S.hlow 0 (by omega) y
  have hA := range_Φ_le_Gam S.b S.c M hcM
  have hpair := sym_pair_bound h2 M hM hinj _ _ hA hA (by
    rintro _ ⟨y, rfl⟩ _ ⟨y', rfl⟩
    show S.b y ⬝ᵥ S.c y' + S.b y' ⬝ᵥ S.c y = 0
    have e := hQ0 (y + y')
    simp only [map_add, add_dotProduct, dotProduct_add] at e
    linear_combination e - hQ0 y - hQ0 y')
  have hrn := LinearMap.finrank_range_add_finrank_ker (Φ S.b S.c)
  have hker : LinearMap.ker (Φ S.b S.c) = K := LinearMap.ker_prod _ _
  rw [hker] at hrn
  have hdim : finrank F (Mn (r + 3) F) = (r + 3) * (r + 3) := by
    simp [Module.finrank_matrix]
  rw [hdim] at hrn
  have e : r + 3 - 2 = r + 1 := by omega
  rw [e] at hK
  nlinarith [hpair, hrn, hK]

/-- **Lower bound for regular symmetric representations of the determinant.** For `n ≥ 3`,
every regular determinantal representation of `det_n` by symmetric matrices over an infinite
field with `2 ≠ 0` has size at least `4 n + 1`. -/
theorem rsdc_det_ge [Infinite F] (h2 : (2 : F) ≠ 0) {n : ℕ} (hn : 3 ≤ n) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : Mn n F →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ X, (A₁ X)ᵀ = A₁ X)
    (hdet : ∀ X, (A₀ + A₁ X).det = X.det) (hreg : A₀.rank + 1 = m) : 4 * n + 1 ≤ m := by
  obtain ⟨ι, _, _, hcard, S, M, hM, hinj, hcM, -⟩ :=
    symm_schur_normal_form (V := Mn n F) (d := n) h2 (by omega) (det : Mn n F → F)
      (fun t X => by rw [det_smul, Fintype.card_fin]) A₀ A₁ hsym₀ hsym₁ hdet hreg
  have := card_ge h2 hn S M hM hinj hcM
  omega

end Main

/-! ### The upper bound for `det_3` -/

section Upper

variable {F : Type*} [Field F]

/-- `det X = ∑ X₀ᵢ E(X)ᵢₖ X₂ₖ` with `E(X)` linear in the middle row. -/
def Emat (X : Mn 3 F) : Matrix (Fin 3) (Fin 3) F :=
  !![0, -X 1 2, X 1 1; X 1 2, 0, -X 1 0; -X 1 1, X 1 0, 0]

def b3 (X : Mn 3 F) : Matrix Unit (Fin 3) F := Matrix.of fun _ i => X 0 i
def c3m (X : Mn 3 F) : Matrix (Fin 3) Unit F := Matrix.of fun k _ => X 2 k

def Bv (X : Mn 3 F) : Matrix Unit (Fin 3 ⊕ Fin 3) F := fromCols (-b3 X) 0
def Cv (X : Mn 3 F) : Matrix (Fin 3 ⊕ Fin 3) Unit F := fromRows 0 (c3m X)
def Nm (X : Mn 3 F) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) F := fromBlocks 1 (-Emat X) 0 1
def wv (X : Mn 3 F) : Matrix (Fin 3 ⊕ Fin 3) Unit F := fromRows (Emat X * c3m X) (c3m X)

theorem det_Nm (X : Mn 3 F) : (Nm X).det = 1 := by
  simp [Nm]

theorem Nm_mul_wv (X : Mn 3 F) : Nm X * wv X = Cv X := by
  simp [Nm, wv, Cv, fromBlocks_mul_fromRows, Matrix.neg_mul]

theorem b3_E_c3 (X : Mn 3 F) (u u' : Unit) : (b3 X * Emat X * c3m X) u u' = X.det := by
  simp [b3, c3m, Emat, Matrix.mul_apply, Fin.sum_univ_three, det_fin_three]
  ring

theorem Bv_mul_wv (X : Mn 3 F) (u u' : Unit) : (Bv X * wv X) u u' = -X.det := by
  rw [Bv, wv, fromCols_mul_fromRows, Matrix.zero_mul, add_zero, Matrix.neg_mul,
    Matrix.neg_apply, ← Matrix.mul_assoc, b3_E_c3]

theorem det_block3 (X : Mn 3 F) :
    (fromBlocks (0 : Matrix Unit Unit F) (Bv X) (Cv X) (Nm X)).det = X.det := by
  have h := det_fromBlocks_mul_det (0 : Matrix Unit Unit F) (Bv X) (Cv X) (Nm X)
  rw [det_Nm, mul_one, mul_one, one_smul] at h
  have hadj : adjugate (Nm X) * Cv X = wv X := by
    rw [← Nm_mul_wv, ← Matrix.mul_assoc, Matrix.adjugate_mul, det_Nm, one_smul, Matrix.one_mul]
  rw [h, Matrix.mul_assoc, hadj, det_unique, Matrix.sub_apply, Bv_mul_wv]
  simp

theorem Emat_add (X Y : Mn 3 F) : Emat (X + Y) = Emat X + Emat Y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Emat] <;> ring

theorem Emat_smul (s : F) (X : Mn 3 F) : Emat (s • X) = s • Emat X := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Emat]

/-- The linear part of the `7 × 7` block matrix. -/
def T₁ : Mn 3 F →ₗ[F] Matrix (Unit ⊕ (Fin 3 ⊕ Fin 3)) (Unit ⊕ (Fin 3 ⊕ Fin 3)) F where
  toFun X := fromBlocks 0 (Bv X) (Cv X) (fromBlocks 0 (-Emat X) 0 0)
  map_add' X Y := by
    rw [Emat_add]
    ext (u | i | k) (u' | j | l) <;> simp [Bv, Cv, b3, c3m] <;> ring
  map_smul' s X := by
    rw [Emat_smul]
    ext (u | i | k) (u' | j | l) <;> simp [Bv, Cv, b3, c3m]

theorem T_sum (X : Mn 3 F) :
    (fromBlocks 0 0 0 1 : Matrix (Unit ⊕ (Fin 3 ⊕ Fin 3)) (Unit ⊕ (Fin 3 ⊕ Fin 3)) F) + T₁ X
      = fromBlocks 0 (Bv X) (Cv X) (Nm X) := by
  simp only [T₁, LinearMap.coe_mk, AddHom.coe_mk, fromBlocks_add, add_zero, zero_add, Nm]
  rw [← fromBlocks_one, fromBlocks_add]
  simp

/-- **Upper bound.** `det_3` has a regular determinantal representation by symmetric
matrices of size `13`, over every field with `2 ≠ 0`. -/
theorem rsdc_det3_le (h2 : (2 : F) ≠ 0) :
    ∃ (A₀ : Matrix (Fin 13) (Fin 13) F) (A₁ : Mn 3 F →ₗ[F] Matrix (Fin 13) (Fin 13) F),
      A₀ᵀ = A₀ ∧ (∀ X, (A₁ X)ᵀ = A₁ X) ∧ (∀ X, (A₀ + A₁ X).det = X.det)
        ∧ A₀.rank + 1 = 13 := by
  refine exists_symm_of_block (ι := Fin 3 ⊕ Fin 3) (n := 13) (by simp) 2⁻¹
    (fromBlocks 0 0 0 1) T₁ (det : Mn 3 F → F) (fun X => ?_) (fun X => ?_) (by simp)
  · rw [T_sum, toBlocks_fromBlocks₂₂, det_Nm]
  · rw [T_sum, det_block3, mul_inv_cancel₀ h2]
    norm_num

end Upper

end PermN.DetN
