/-
Main theorem for `n = 6`: every regular determinantal representation of the 6×6 permanent
over an infinite field of characteristic ≠ 2 has size at least 21.
-/
import PermN.Schur
import PermN.Hyperbolic
import Perm6.Witness

open Matrix Module Polynomial PermN

namespace Perm6

/-- 6×6 matrices. -/
abbrev M6 (F : Type*) := Mn 6 F

variable {F : Type*} [Field F]

/-- Coefficient comparison for polynomial functions on an infinite field. -/
theorem poly7 [Infinite F] (c0 c1 c2 c3 d0 d1 d2 d3 d4 : F)
    (h : ∀ x : F, c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3
      = x ^ 2 * (d0 + x * d1 + x ^ 2 * d2 + x ^ 3 * d3 + x ^ 4 * d4)) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = d0 := by
  set p : F[X] := C c0 + C c1 * X + C (c2 - d0) * X ^ 2 + C (c3 - d1) * X ^ 3
    + C (-d2) * X ^ 4 + C (-d3) * X ^ 5 + C (-d4) * X ^ 6 with hp
  have hp0 : p = 0 := by
    apply Polynomial.funext
    intro x
    simp only [hp, eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_zero]
    linear_combination h x
  have e : ∀ n, p.coeff n = 0 := fun n => by rw [hp0, coeff_zero]
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  simp [hp, coeff_C, coeff_X, coeff_X_pow, coeff_C_mul, sub_mul] at e0 e1 e2
  exact ⟨e0, e1, sub_eq_zero.mp e2⟩

section Schur

variable {ι : Type} [Fintype ι] [DecidableEq ι] (S : SchurData 6 F ι)

theorem hQ0 : ∀ y, S.b y ⬝ᵥ S.c y = 0 := fun y => by
  simpa using S.hlow 0 (by norm_num) y

theorem hQ1 : ∀ y, tri (S.b y) (S.D y) (S.c y) = 0 := fun y => by
  simpa [tri] using S.hlow 1 (by norm_num) y

theorem hQ2 : ∀ y, tri (S.b y) (S.D y ^ 2) (S.c y) = 0 := fun y =>
  S.hlow 2 (by norm_num) y

theorem hQ3 : ∀ y, tri (S.b y) (S.D y ^ 3) (S.c y) = 0 := fun y =>
  S.hlow 3 (by norm_num) y

theorem hTop : ∀ y, tri (S.b y) (S.D y ^ 4) (S.c y) = y.permanent := fun y => S.htop y

/-- The endpoint kernel `K = ker b ∩ ker c`. -/
def K : Submodule F (M6 F) := LinearMap.ker S.b ⊓ LinearMap.ker S.c

theorem hb {z : M6 F} (hz : z ∈ K S) : S.b z = 0 := LinearMap.mem_ker.mp hz.1
theorem hc {z : M6 F} (hz : z ∈ K S) : S.c z = 0 := LinearMap.mem_ker.mp hz.2

/-- The quadratic part `b(y) D(z)⁴ c(y)`. -/
def G (z y : M6 F) : F := tri (S.b y) (S.D z ^ 4) (S.c y)

/-- The cubic part. -/
def C3 (z y : M6 F) : F :=
  tri (S.b y) (S.D z ^ 3 * S.D y + S.D z ^ 2 * S.D y * S.D z + S.D z * S.D y * S.D z ^ 2
    + S.D y * S.D z ^ 3) (S.c y)

theorem perm_line {z : M6 F} (hz : z ∈ K S) (y : M6 F) :
    ∃ g2 g3 g4 : F, ∀ lam : F, permanent (z + lam • y)
      = lam ^ 2 * (G S z y + lam * C3 S z y + lam ^ 2 * g2 + lam ^ 3 * g3 + lam ^ 4 * g4) := by
  obtain ⟨g2, g3, h⟩ := quartic_expand S.b S.c S.D (hb S hz) (hc S hz) y
  exact ⟨g2, g3, _, fun lam => (hTop S _).symm.trans (h lam)⟩

variable [Infinite F]

/-- On `K` the gradient of the permanent vanishes. -/
theorem grad_zero {z : M6 F} (hz : z ∈ K S) (p : Cell 6) :
    Δ p permanent z = 0 ∧ G S z (E p) = 0 := by
  obtain ⟨g2, g3, g4, hl⟩ := perm_line S hz (E p)
  obtain ⟨-, h1, h2⟩ := poly7 (permanent z) (Δ p permanent z) 0 0 (G S z (E p))
    (C3 S z (E p)) g2 g3 g4 (fun x => by rw [← hl x, affEntry_permanent p z x]; ring)
  exact ⟨h1, h2.symm⟩

/-- On `K` the Hessian of the permanent is the polarisation of `b D(z)⁴ c`. -/
theorem hess_eq {z : M6 F} (hz : z ∈ K S) (p q : Cell 6) :
    Δ p (Δ q permanent) z
      = tri (S.b (E p)) (S.D z ^ 4) (S.c (E q)) + tri (S.b (E q)) (S.D z ^ 4) (S.c (E p)) := by
  obtain ⟨g2, g3, g4, hl⟩ := perm_line S hz (E p + E q)
  obtain ⟨-, -, h2⟩ := poly7 (permanent z) (Δ p permanent z + Δ q permanent z)
    (Δ p (Δ q permanent) z) 0 (G S z (E p + E q)) (C3 S z (E p + E q)) g2 g3 g4
    (fun x => by
      rw [← hl x, smul_add, ← add_assoc, affEntry_permanent.two p q z x x]; ring)
  have hp := (grad_zero S hz p).2
  have hq := (grad_zero S hz q).2
  rw [h2]
  simp only [G, map_add, tri_add_left, tri_add_right] at hp hq ⊢
  linear_combination hp + hq

/-- On `K` the cubic coefficient is the cubic part. -/
theorem c3_eq {z : M6 F} (hz : z ∈ K S) (y : M6 F) : c3 z y = C3 S z y := by
  obtain ⟨g2, g3, g4, hl⟩ := perm_line S hz y
  exact c3_eq_of_line z y (G S z y) (C3 S z y) g2 g3 g4 hl

theorem finrank_M6 : finrank F (M6 F) = 36 := by
  simp [Module.finrank_matrix]

theorem hpol (h2 : (2 : F) ≠ 0) {z : M6 F} (hz : z ∈ K S) :
    ∀ k, k ≤ 3 → ∀ y y' : M6 F,
      tri (S.b y) (S.D z ^ k) (S.c y') + tri (S.b y') (S.D z ^ k) (S.c y) = 0 := by
  intro k hk y y'
  interval_cases k
  · have := pol0 S.b S.c (hQ0 S) y y'
    simpa [tri] using this
  · have := pol1 S.b S.c S.D (hQ1 S) (hb S hz) (hc S hz) y y'
    simpa using this
  · exact pol2 S.b S.c S.D (hQ2 S) (hb S hz) (hc S hz) h2 y y'
  · exact pol3 S.b S.c S.D (hQ3 S) h2 (hb S hz) (hc S hz) y y'

/-- The two-step Krylov inequality with a Hessian minor. -/
theorem rank_bound (h2 : (2 : F) ≠ 0) {z : M6 F} (hz : z ∈ K S) {κ : Type} [Fintype κ]
    [DecidableEq κ] (Pc Qc : κ → Cell 6)
    (hdet : (Matrix.of fun i j => Δ (Pc i) (Δ (Qc j) permanent) z).det ≠ 0) :
    72 + 3 * Fintype.card κ ≤ 2 * Fintype.card ι + 2 * finrank F (K S) := by
  have key := krylov_bound_6 S.b S.c S.D (hpol S h2 hz)
    (fun i => E (Pc i)) (fun j => E (Qc j)) (by
      intro a ha
      apply Matrix.eq_zero_of_vecMul_eq_zero hdet
      funext j
      simp only [vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← ha j]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hess_eq S hz])
  rw [finrank_M6] at key
  exact key

theorem dim_bound (h2 : (2 : F) ≠ 0) : 36 ≤ Fintype.card ι + finrank F (K S) := by
  have key : 2 * finrank F (M6 F) + 3 * Fintype.card (Fin 0)
      ≤ 2 * Fintype.card ι + 2 * finrank F (K S) :=
    krylov_bound_6 S.b S.c S.D (hpol S h2 (z := 0) (zero_mem _)) (κ := Fin 0)
      Fin.elim0 Fin.elim0 (fun a _ => Subsingleton.elim _ _)
  rw [finrank_M6] at key
  simp only [Fintype.card_fin, mul_zero, add_zero] at key
  omega

/-- In the Lagrangian and in the codimension-one case, the cubic coefficient vanishes on the
kernel of a bilinear form. -/
theorem exists_lam6 (h2 : (2 : F) ≠ 0) (hdim : Fintype.card ι + finrank F (K S) ≤ 37) :
    ∃ lam : M6 F →ₗ[F] M6 F →ₗ[F] F, ∀ z ∈ K S, ∀ y, lam z y = 0 → c3 z y = 0 := by
  obtain ⟨lam, hlam⟩ := exists_lam S.b S.c S.D (hQ0 S) (hQ1 S) (hQ2 S) h2
    (by rw [finrank_M6]; exact hdim)
  refine ⟨lam, fun z hz y hl => ?_⟩
  obtain ⟨w, hbw, hcw⟩ := hlam z (hb S hz) (hc S hz) y hl
  rw [c3_eq S hz]
  exact pointwise_cubic_6 S.b S.c S.D (hQ1 S) (hQ2 S) (hQ3 S) h2 (hb S hz) (hc S hz) hbw hcw

/-- A pattern among the pivots with a nonsingular integer Gram matrix forces a rank bound. -/
theorem pattern_rank (h2 : (2 : F) ≠ 0) {κ : Type} [Fintype κ] [DecidableEq κ]
    (P : Cell 6 → Prop) [DecidablePred P] {ρ γ : Equiv.Perm (Fin 6)}
    (hemb : ∀ p, P p → (ρ p.1, γ p.2) ∈ pivots (K S)) (Pc Qc : κ → Cell 6) (Gz : κ → κ → ℤ)
    (hG : ∀ i j, Δ (Pc i) (Δ (Qc j) permanent) (Ind ℤ P) = Gz i j)
    (hdet : (Matrix.of fun i j => ((Gz i j : ℤ) : F)).det ≠ 0) :
    72 + 3 * Fintype.card κ ≤ 2 * Fintype.card ι + 2 * finrank F (K S) := by
  obtain ⟨z, hz, hfz⟩ := pattern_minor (K S) P ρ γ hemb Pc Qc Gz hG hdet
  exact rank_bound S h2 hz _ _ hfz

include S in
/-- The Schur data of a regular representation of `perm₆` has `h ≥ 20`. -/
theorem card_ge_20 (h2 : (2 : F) ≠ 0) : 20 ≤ Fintype.card ι := by
  by_contra hlt
  have hh : Fintype.card ι ≤ 19 := by omega
  have hdim := dim_bound S h2
  have hds : finrank F (K S) ≤ (pivots (K S)).card := finrank_le_card_pivots (K S)
  have hgrad : ∀ z ∈ K S, ∀ p, Δ p permanent z = 0 := fun z hz p => (grad_zero S hz p).1
  have hP5 : ¬Emb (Pdiag 5) (pivots (K S)) := by
    rintro ⟨ρ, γ, hemb⟩
    exact pattern_grad (K S) (Pdiag 5) ρ γ hemb hgrad (5, 5) w5
  by_cases h23 : 23 ≤ (pivots (K S)).card
  · rcases emb23 _ h23 with h | ⟨h24, ⟨ρ, γ, hemb⟩ | ⟨ρ, γ, hemb⟩⟩
    · exact hP5 h
    · have := pattern_rank S h2 PR6s (fun p hp => hemb p (PR6s_sub p hp)) PcR QcR
        (gBlock B4) w6R (det_gB4 h2)
      simp only [Fintype.card_sum, Fintype.card_fin] at this
      omega
    · have := pattern_rank S h2 (PT PR6s) (fun p hp => hemb p (PR6s_sub _ hp)) (swapC PcR)
        (swapC QcR) (gBlock B4) w6C (det_gB4 h2)
      simp only [Fintype.card_sum, Fintype.card_fin] at this
      omega
  by_cases h19 : 19 ≤ (pivots (K S)).card
  · obtain ⟨ρ, γ, hemb⟩ := emb_diag (pivots (K S)) 4 (by norm_num) (by omega)
    have := pattern_rank S h2 (Pdiag 4) hemb Pc4 Qc4 g4 w4 det_g4
    simp only [Fintype.card_fin] at this
    omega
  · obtain ⟨ρ, γ, hemb⟩ := emb_diag (pivots (K S)) 3 (by norm_num) (by omega)
    obtain ⟨lam, hlam⟩ := exists_lam6 S h2 (by omega)
    obtain ⟨ℓ, hℓ⟩ := pattern_hyperplane (K S) (Pdiag 3) ρ γ hemb lam hlam
    exact no_hyperplane ℓ hℓ

end Schur

/-- **Main theorem.** Let `F` be an infinite field of characteristic `≠ 2`. If
`det (A₀ + A₁(X)) = perm₆(X)` for an affine-linear `m × m` matrix with `rank A₀ = m - 1`
(a *regular* determinantal representation), then `m ≥ 21`. -/
theorem rdc_perm6_ge_21 [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : M6 F →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hdet : ∀ X : M6 F, (A₀ + A₁ X).det = X.permanent) (hreg : A₀.rank + 1 = m) :
    21 ≤ m := by
  obtain ⟨ι, _, _, hcard, ⟨S⟩⟩ := schur_normal_form (by norm_num) A₀ A₁ hdet hreg
  have := card_ge_20 S h2
  omega

/-- Scaled version: `det (A₀ + A₁ X) = c · perm₆ X` with `c ≠ 0` (e.g. `c = -1`). -/
theorem rdc_perm6_ge_21_scaled [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : M6 F →ₗ[F] Matrix (Fin m) (Fin m) F)
    (c : F) (hc : c ≠ 0)
    (hdet : ∀ X : M6 F, (A₀ + A₁ X).det = c * X.permanent) (hreg : A₀.rank + 1 = m) :
    21 ≤ m := by
  have hm : 0 < m := by
    by_contra h
    have h0 : m = 0 := by omega
    subst h0
    have := hdet 0
    simp at this
  let i0 : Fin m := ⟨0, hm⟩
  let Dg : Matrix (Fin m) (Fin m) F := diagonal (fun i => if i = i0 then c⁻¹ else 1)
  have hD : Dg.det = c⁻¹ := by simp [Dg, det_diagonal]
  apply rdc_perm6_ge_21 h2 (Dg * A₀) ((LinearMap.mulLeft F Dg).comp A₁)
  · intro X
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← mul_add, det_mul, hD, hdet, inv_mul_cancel_left₀ hc]
  · rw [rank_mul_eq_right_of_isUnit_det _ _ (by rw [hD]; exact (inv_ne_zero hc).isUnit)]
    exact hreg

/-- The main theorem with the linear part given by its 36 coefficient matrices. -/
theorem rdc_perm6_ge_21' [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (B : Fin 6 → Fin 6 → Matrix (Fin m) (Fin m) F)
    (hdet : ∀ X : Matrix (Fin 6) (Fin 6) F,
      (A₀ + ∑ i, ∑ j, X i j • B i j).det = X.permanent)
    (hreg : A₀.rank + 1 = m) : 21 ≤ m := by
  let A₁ : M6 F →ₗ[F] Matrix (Fin m) (Fin m) F :=
    { toFun := fun X => ∑ i, ∑ j, X i j • B i j
      map_add' := fun X Y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun s X => by simp [mul_smul, Finset.smul_sum] }
  exact rdc_perm6_ge_21 h2 A₀ A₁ hdet hreg

/-- The complex case: `rdc_ℂ(perm₆) ≥ 21`. -/
theorem rdc_perm6_complex {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℂ)
    (B : Fin 6 → Fin 6 → Matrix (Fin m) (Fin m) ℂ)
    (hdet : ∀ X : Matrix (Fin 6) (Fin 6) ℂ,
      (A₀ + ∑ i, ∑ j, X i j • B i j).det = X.permanent)
    (hreg : A₀.rank + 1 = m) : 21 ≤ m :=
  rdc_perm6_ge_21' (by norm_num) A₀ B hdet hreg

end Perm6
