import PermN.DetHeight
import PermN.Symm

/-!
# `sdc(det_4) ≥ 21`

Every symmetric determinantal representation of the `4 × 4` determinant over an infinite field
with `2 ≠ 0` has size at least `21` (the general bound `4 n + 1` gives `17`).

Proof: the representation is regular (`regular_of_symm_rep`).  In the symmetric Schur normal
form the Krylov inequality of degree `4` (`krylov_bound_4_B`) at a point `z` of the endpoint
kernel `K` with a nonsingular Hessian minor of size `κ` gives
`2 · 16 + κ ≤ |ι| + 2 dim K`.
* If the pivot pattern of `K` contains a matching of size `2`, the torus degeneration gives a
  point `z ∈ K` with a nonsingular Hessian minor of size `4` (the Hessian of `det_4` at
  `diag(1, 1, 0, 0)`), and `dim K ≤ 8`; so `|ι| ≥ 20`.
* Otherwise (König) `K` has at most `4` pivots, so `dim K ≤ 4` and `|ι| ≥ 24`.
-/

open Matrix Module Polynomial

namespace PermN.Det4

/-! ### The Hessian of `det` on the endpoint kernel -/

section Hess

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
  (b c : Mn n F →ₗ[F] (ι → F)) (D : Mn n F →ₗ[F] Matrix ι ι F)
  {z : Mn n F} (hbz : b z = 0) (hcz : c z = 0) {r : ℕ}
  (htop : ∀ y : Mn n F, tri (b y) (D y ^ (r + 1)) (c y) = y.det)

include hbz hcz htop in
theorem det_line (y : Mn n F) :
    ∃ R : F[X], ∀ lam : F, det (z + lam • y)
      = lam ^ 2 * (tri (b y) (D z ^ (r + 1)) (c y)
        + lam * tri (b y) (S1 (D z) (D y) (r + 1)) (c y) + lam ^ 2 * R.eval lam) := by
  obtain ⟨R, hR⟩ := line_expand b c D hbz hcz (r + 1) y
  exact ⟨R, fun lam => (htop _).symm.trans (hR lam)⟩

include hbz hcz htop in
theorem grad_det [Infinite F] (p : Cell n) :
    Δ p (det : Mn n F → F) z = 0 ∧ tri (b (E p)) (D z ^ (r + 1)) (c (E p)) = 0 := by
  obtain ⟨R, hR⟩ := det_line b c D hbz hcz htop (E p)
  obtain ⟨-, h1, h2⟩ := coeffs_low (det z) (Δ p det z) 0 _ _ R
    (fun x => by rw [← hR x, PermN.DetN.affEntry_det p z x]; ring)
  exact ⟨h1, h2.symm⟩

include hbz hcz htop in
theorem hess_det [Infinite F] (p q : Cell n) :
    Δ p (Δ q (det : Mn n F → F)) z
      = tri (b (E p)) (D z ^ (r + 1)) (c (E q)) + tri (b (E q)) (D z ^ (r + 1)) (c (E p)) := by
  obtain ⟨R, hR⟩ := det_line b c D hbz hcz htop (E p + E q)
  obtain ⟨-, -, h2⟩ := coeffs_low (det z) (Δ p det z + Δ q det z) (Δ p (Δ q det) z) _ _ R
    (fun x => by
      rw [← hR x, smul_add, ← add_assoc, (PermN.DetN.affEntry_det).two p q z x x]; ring)
  have hp := (grad_det b c D hbz hcz htop p).2
  have hq := (grad_det b c D hbz hcz htop q).2
  rw [h2]
  simp only [map_add, tri_add_left, tri_add_right] at hp hq ⊢
  linear_combination hp + hq

end Hess

/-! ### A nonsingular Hessian minor among the pivots -/

section Pattern

variable {F : Type*} [Field F] {n : ℕ}

theorem hess_submatrix (ρ γ : Equiv.Perm (Fin n)) (σ : F)
    (hσ : ∀ A : Mn n F, (A.submatrix ρ γ).det = σ * A.det) (p q : Cell n) (z : Mn n F) :
    Δ p (Δ q (det : Mn n F → F)) (z.submatrix ρ γ)
      = σ * Δ (ρ p.1, γ p.2) (Δ (ρ q.1, γ q.2) (det : Mn n F → F)) z := by
  have h1 : ∀ w : Mn n F, Δ q (det : Mn n F → F) (w.submatrix ρ γ)
      = Δ (ρ q.1, γ q.2) (fun w : Mn n F => σ * det w) w :=
    fun w => Δ_submatrix ρ γ hσ q w
  rw [Δ_submatrix ρ γ h1 p z]
  simp only [Δ]
  ring

/-- A nonsingular Hessian minor of `det` at a pattern among the pivots gives a point of `K`
with a nonsingular Hessian minor. -/
theorem pattern_minor_det [Infinite F] (K : Submodule F (Mn n F)) (P : Cell n → Prop)
    [DecidablePred P] (ρ γ : Equiv.Perm (Fin n)) (hemb : ∀ p, P p → (ρ p.1, γ p.2) ∈ pivots K)
    {κ : Type} [Fintype κ] [DecidableEq κ] (Pc Qc : κ → Cell n)
    (hdet : (Matrix.of fun i j => Δ (Pc i) (Δ (Qc j) (det : Mn n F → F)) (Ind F P)).det ≠ 0) :
    ∃ z ∈ K, (Matrix.of fun i j => Δ (ρ (Pc i).1, γ (Pc i).2)
      (Δ (ρ (Qc j).1, γ (Qc j).2) (det : Mn n F → F)) z).det ≠ 0 := by
  obtain ⟨σ, hσ, hσdet⟩ := det_submatrix_equiv_sign (F := F) ρ γ
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  let π : Cell n → Cell n := fun p => (ρ p.1, γ p.2)
  let f : Mn n F → F := fun z =>
    (Matrix.of fun i j => Δ (π (Pc i)) (Δ (π (Qc j)) (det : Mn n F → F)) z).det
  have hpoly : f ∈ polyAlg n F :=
    det_mem _ (fun i j => ((PermN.DetN.good_det.diff _).diff _).poly)
  have hhom : Hom (∑ i, wt (π (Pc i)) + ∑ j, wt (π (Qc j))) (Wn n * Fintype.card κ) f :=
    det_hom _ _ _ (fun i j => by
      have h := (((PermN.DetN.good_det (R := F) (n := n)).diff (π (Qc j))).diff (π (Pc i))).hom
      rw [show 0 + wt (π (Qc j)) + wt (π (Pc i)) = wt (π (Pc i)) + wt (π (Qc j)) by omega] at h
      exact h)
  obtain ⟨c, hc⟩ := z0_span (F := F) ρ γ P (pivots K) hemb
  have hf0 : f (z0 ρ γ P) ≠ 0 := by
    have hmat : (Matrix.of fun i j =>
        Δ (π (Pc i)) (Δ (π (Qc j)) (det : Mn n F → F)) (z0 ρ γ P : Mn n F))
        = σ⁻¹ • Matrix.of fun i j => Δ (Pc i) (Δ (Qc j) (det : Mn n F → F)) (Ind F P) := by
      ext i j
      have h := hess_submatrix ρ γ σ hσdet (Pc i) (Qc j) (z0 ρ γ P : Mn n F)
      rw [z0_submatrix] at h
      rw [Matrix.smul_apply, Matrix.of_apply, Matrix.of_apply, h, smul_eq_mul,
        inv_mul_cancel_left₀ hσ0]
    show (Matrix.of fun i j =>
      Δ (π (Pc i)) (Δ (π (Qc j)) (det : Mn n F → F)) (z0 ρ γ P : Mn n F)).det ≠ 0
    rw [hmat, det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hσ0)) hdet
  by_contra hall
  push Not at hall
  have := torus K hpoly hhom hall c
  rw [← hc] at this
  exact hf0 this

end Pattern

/-! ### The Hessian of `det_4` at `diag(1, 1, 0, 0)` -/

section Block

variable {F : Type*} [Field F]

/-- `diag(1, 1, W)`. -/
def MW (W : Matrix (Fin 2) (Fin 2) F) : Mn 4 F :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, W 0 0, W 0 1; 0, 0, W 1 0, W 1 1]

theorem det_MW (W : Matrix (Fin 2) (Fin 2) F) : (MW W).det = W.det := by
  rw [det_fin_two, MW, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Matrix.submatrix]
  ring

/-- The cells of the lower right `2 × 2` block. -/
def cb (p : Fin 2 × Fin 2) : Cell 4 := (Fin.natAdd 2 p.1, Fin.natAdd 2 p.2)

theorem MW_add_E (W : Matrix (Fin 2) (Fin 2) F) (p : Fin 2 × Fin 2) :
    MW W + E (cb p) = MW (W + Matrix.single p.1 p.2 1) := by
  obtain ⟨a, b⟩ := p
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [MW, cb, E_apply, Fin.ext_iff]

theorem Ind_eq_MW : (Ind F (Pdiag (n := 4) 2) : Mn 4 F) = MW 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Ind, Pdiag, MW]

theorem hess_val (p q : Fin 2 × Fin 2) :
    Δ (cb p) (Δ (cb q) (det : Mn 4 F → F)) (Ind F (Pdiag 2))
      = (Matrix.single p.1 p.2 (1 : F) + Matrix.single q.1 q.2 1).det := by
  simp only [Δ, Ind_eq_MW, MW_add_E, det_MW, zero_add]
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [det_fin_two]

def P2 : Fin 4 → Fin 2 × Fin 2 := ![(0, 0), (1, 1), (0, 1), (1, 0)]
def Q2 : Fin 4 → Fin 2 × Fin 2 := ![(1, 1), (0, 0), (1, 0), (0, 1)]

theorem hdet4 :
    (Matrix.of fun i j => Δ (cb (P2 i)) (Δ (cb (Q2 j)) (det : Mn 4 F → F))
      (Ind F (Pdiag 2))).det ≠ 0 := by
  have hm : (Matrix.of fun i j => Δ (cb (P2 i)) (Δ (cb (Q2 j)) (det : Mn 4 F → F))
      (Ind F (Pdiag 2))) = diagonal ![1, 1, -1, -1] := by
    ext i j
    rw [Matrix.of_apply, hess_val]
    fin_cases i <;> fin_cases j <;> simp [P2, Q2, det_fin_two]
  rw [hm, det_diagonal, Fin.prod_univ_four]
  norm_num

end Block

/-! ### The bound -/

section Main

variable {F : Type*} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem card_ge4 [Infinite F] (h2 : (2 : F) ≠ 0)
    (S : SchurDataV (det : Mn 4 F → F) 4 ι) (M : Matrix ι ι F) (hM : Mᵀ = M)
    (hinj : Function.Injective M.mulVec) (hcM : ∀ y, S.c y = M *ᵥ S.b y)
    (hDM : ∀ z, S.D z * M = M * (S.D z)ᵀ) : 20 ≤ Fintype.card ι := by
  have htop : ∀ y : Mn 4 F, tri (S.b y) (S.D y ^ (1 + 1)) (S.c y) = y.det := fun y => S.htop y
  have hpol : ∀ z, S.b z = 0 → S.c z = 0 → ∀ k, k ≤ 1 → ∀ y y' : Mn 4 F,
      tri (S.b y) (S.D z ^ k) (S.c y') + tri (S.b y') (S.D z ^ k) (S.c y) = 0 :=
    fun z hbz hcz k hk y y' =>
      pol_gen S.b S.c S.D hbz hcz (r := 1) (fun k hk y => S.hlow k (by omega) y) k hk y y'
  have hB := budget4_sym S.b S.c S.D M hcM hDM h2 hM hinj hpol
  set K : Submodule F (Mn 4 F) := LinearMap.ker S.b ⊓ LinearMap.ker S.c with hK
  have hKb : ∀ z ∈ K, S.b z = 0 := fun z hz => LinearMap.mem_ker.mp hz.1
  have hKc : ∀ z ∈ K, S.c z = 0 := fun z hz => LinearMap.mem_ker.mp hz.2
  have hV : finrank F (Mn 4 F) = 16 := by simp [Module.finrank_matrix]
  by_cases hcard : (2 - 1) * 4 < (pivots K).card
  · obtain ⟨ρ, γ, hemb⟩ := emb_diag (pivots K) 2 (by norm_num) hcard
    obtain ⟨z, hz, hdz⟩ := pattern_minor_det K (Pdiag 2) ρ γ hemb
      (fun i => cb (P2 i)) (fun j => cb (Q2 j)) hdet4
    have hKdim : finrank F K ≤ (4 - 2) * 4 :=
      PermN.DetN.finrank_le_of_grad_zero (by norm_num) K (fun w hw p =>
        PermN.DetN.grad_zero_det S.b S.c S.D (hKb w hw) (hKc w hw) (r := 1) htop p)
    have key := krylov_bound_4_B S.b S.c S.D (hpol z (hKb z hz) (hKc z hz))
      (fun i => (E (ρ (cb (P2 i)).1, γ (cb (P2 i)).2) : Mn 4 F))
      (fun j => (E (ρ (cb (Q2 j)).1, γ (cb (Q2 j)).2) : Mn 4 F))
      (hB.lin z (hKb z hz) (hKc z hz) (Fin 4) _)
      (fun a ha => by
        apply Matrix.eq_zero_of_vecMul_eq_zero hdz
        funext j
        simp only [vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
        rw [← ha j]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hess_det S.b S.c S.D (hKb z hz) (hKc z hz) htop])
    rw [hV, Fintype.card_fin] at key
    have key' : 2 * 16 + 4 ≤ Fintype.card ι + 2 * finrank F K := by
      convert key using 3
    omega
  · push Not at hcard
    have hKdim := (finrank_le_card_pivots K).trans hcard
    have key := krylov_bound_4_B S.b S.c S.D (hpol 0 (map_zero _) (map_zero _)) (κ := Fin 0)
      Fin.elim0 Fin.elim0 (hB.lin 0 (map_zero _) (map_zero _) (Fin 0) Fin.elim0)
      (fun a _ => Subsingleton.elim _ _)
    rw [hV] at key
    simp only [Fintype.card_fin, add_zero] at key
    have key' : 2 * 16 ≤ Fintype.card ι + 2 * finrank F K := by
      convert key using 3
    omega

/-- **Regular symmetric representations of `det_4` have size at least `21`.** -/
theorem rsdc_det4_ge [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : Mn 4 F →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ X, (A₁ X)ᵀ = A₁ X)
    (hdet : ∀ X, (A₀ + A₁ X).det = X.det) (hreg : A₀.rank + 1 = m) : 21 ≤ m := by
  obtain ⟨ι, _, _, hcard, S, M, hM, hinj, hcM, hDM⟩ :=
    symm_schur_normal_form (V := Mn 4 F) (d := 4) h2 (by norm_num) (det : Mn 4 F → F)
      (fun t X => by rw [det_smul, Fintype.card_fin]) A₀ A₁ hsym₀ hsym₁ hdet hreg
  have := card_ge4 h2 S M hM hinj hcM hDM
  omega

/-- **`sdc(det_4) ≥ 21`**: every symmetric determinantal representation of `det_4` over an
infinite field with `2 ≠ 0` has size at least `21`. -/
theorem sdc_det4_ge [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : Mn 4 F →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ X, (A₁ X)ᵀ = A₁ X)
    (hdet : ∀ X, (A₀ + A₁ X).det = X.det) : 21 ≤ m :=
  rsdc_det4_ge h2 A₀ A₁ hsym₀ hsym₁ hdet
    (PermN.DetN.regular_of_symm_rep h2 (by norm_num) A₀ A₁ hsym₀ hsym₁ hdet)

end Main

end PermN.Det4
