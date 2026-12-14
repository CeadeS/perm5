/-
Main theorem for `n = 5`: every regular determinantal representation of the 5×5 permanent
over an infinite field of characteristic ≠ 2 has size at least 18.
-/
import PermN.Schur
import PermN.Hyperbolic
import Perm5.Witness

open Matrix Module Polynomial PermN

namespace Perm5

/-- 5×5 matrices. -/
abbrev M5 (F : Type*) := Mn 5 F

variable {F : Type*} [Field F]

/-- Coefficient comparison for polynomial functions on an infinite field. -/
theorem poly6 [Infinite F] (c0 c1 c2 c3 d0 d1 d2 d3 : F)
    (h : ∀ x : F, c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3
      = x ^ 2 * (d0 + x * d1 + x ^ 2 * d2 + x ^ 3 * d3)) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = d0 ∧ c3 = d1 := by
  set p : F[X] := C c0 + C c1 * X + C (c2 - d0) * X ^ 2 + C (c3 - d1) * X ^ 3
    + C (-d2) * X ^ 4 + C (-d3) * X ^ 5 with hp
  have hp0 : p = 0 := by
    apply Polynomial.funext
    intro x
    simp only [hp, eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_zero]
    linear_combination h x
  have e : ∀ n, p.coeff n = 0 := fun n => by rw [hp0, coeff_zero]
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  simp [hp, coeff_C, coeff_X, coeff_X_pow, coeff_C_mul, sub_mul] at e0 e1 e2 e3
  exact ⟨e0, e1, sub_eq_zero.mp e2, sub_eq_zero.mp e3⟩

section Schur

variable {ι : Type} [Fintype ι] [DecidableEq ι] (S : SchurData 5 F ι)

theorem hQ0 : ∀ y, S.b y ⬝ᵥ S.c y = 0 := fun y => by
  simpa using S.hlow 0 (by norm_num) y

theorem hQ1 : ∀ y, tri (S.b y) (S.D y) (S.c y) = 0 := fun y => by
  simpa [tri] using S.hlow 1 (by norm_num) y

theorem hQ2 : ∀ y, tri (S.b y) (S.D y ^ 2) (S.c y) = 0 := fun y =>
  S.hlow 2 (by norm_num) y

theorem hTop : ∀ y, tri (S.b y) (S.D y ^ 3) (S.c y) = y.permanent := fun y => S.htop y

/-- The endpoint kernel `K = ker b ∩ ker c`. -/
def K : Submodule F (M5 F) := LinearMap.ker S.b ⊓ LinearMap.ker S.c

theorem hb {z : M5 F} (hz : z ∈ K S) : S.b z = 0 := LinearMap.mem_ker.mp hz.1
theorem hc {z : M5 F} (hz : z ∈ K S) : S.c z = 0 := LinearMap.mem_ker.mp hz.2

/-- The quadratic part `b(y) D(z)³ c(y)`. -/
def G (z y : M5 F) : F := tri (S.b y) (S.D z ^ 3) (S.c y)

/-- The cubic part `b(y) (D(z)²D(y) + D(z)D(y)D(z) + D(y)D(z)²) c(y)`. -/
def C3 (z y : M5 F) : F :=
  tri (S.b y) (S.D z ^ 2 * S.D y + S.D z * S.D y * S.D z + S.D y * S.D z ^ 2) (S.c y)

theorem perm_line {z : M5 F} (hz : z ∈ K S) (y : M5 F) :
    ∃ g2 g3 : F, ∀ lam : F, permanent (z + lam • y)
      = lam ^ 2 * (G S z y + lam * C3 S z y + lam ^ 2 * g2 + lam ^ 3 * g3) :=
  ⟨_, _, fun lam => (hTop S _).symm.trans
    (cubic_expand S.b S.c S.D (hb S hz) (hc S hz) y lam)⟩

variable [Infinite F]

/-- On `K` the gradient of the permanent vanishes. -/
theorem grad_zero {z : M5 F} (hz : z ∈ K S) (p : Cell 5) :
    Δ p permanent z = 0 ∧ G S z (E p) = 0 := by
  obtain ⟨g2, g3, hl⟩ := perm_line S hz (E p)
  obtain ⟨-, h1, h2, -⟩ := poly6 (permanent z) (Δ p permanent z) 0 0 (G S z (E p))
    (C3 S z (E p)) g2 g3 (fun x => by rw [← hl x, affEntry_permanent p z x]; ring)
  exact ⟨h1, h2.symm⟩

/-- On `K` the Hessian of the permanent is the polarisation of `b D(z)³ c`. -/
theorem hess_eq {z : M5 F} (hz : z ∈ K S) (p q : Cell 5) :
    Δ p (Δ q permanent) z
      = tri (S.b (E p)) (S.D z ^ 3) (S.c (E q)) + tri (S.b (E q)) (S.D z ^ 3) (S.c (E p)) := by
  obtain ⟨g2, g3, hl⟩ := perm_line S hz (E p + E q)
  obtain ⟨-, -, h2, -⟩ := poly6 (permanent z) (Δ p permanent z + Δ q permanent z)
    (Δ p (Δ q permanent) z) 0 (G S z (E p + E q)) (C3 S z (E p + E q)) g2 g3
    (fun x => by
      rw [← hl x, smul_add, ← add_assoc, affEntry_permanent.two p q z x x]; ring)
  have hp := (grad_zero S hz p).2
  have hq := (grad_zero S hz q).2
  rw [h2]
  simp only [G, map_add, tri_add_left, tri_add_right] at hp hq ⊢
  linear_combination hp + hq

/-- On `K` the cubic coefficient is the cubic part. -/
theorem c3_eq {z : M5 F} (hz : z ∈ K S) (y : M5 F) : c3 z y = C3 S z y := by
  obtain ⟨g2, g3, hl⟩ := perm_line S hz y
  exact c3_eq_of_line z y (G S z y) (C3 S z y) g2 g3 0 (fun lam => by rw [hl]; ring)

theorem finrank_M5 : finrank F (M5 F) = 25 := by
  simp [Module.finrank_matrix]

/-- `h ≥ 25 - dim K + rank`, with the rank certified by a nonzero minor of the Hessian. -/
theorem rank_bound (h2 : (2 : F) ≠ 0) {z : M5 F} (hz : z ∈ K S) {κ : Type} [Fintype κ]
    [DecidableEq κ] (Pc Qc : κ → Cell 5)
    (hdet : (Matrix.of fun i j => Δ (Pc i) (Δ (Qc j) permanent) z).det ≠ 0) :
    25 + Fintype.card κ ≤ Fintype.card ι + finrank F (K S) := by
  have key := krylov_bound S.b S.c S.D (hQ0 S) (hQ1 S) (hQ2 S) h2 (hb S hz) (hc S hz)
    (fun i => E (Pc i)) (fun j => E (Qc j)) (by
      intro a ha
      apply Matrix.eq_zero_of_vecMul_eq_zero hdet
      funext j
      simp only [vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← ha j]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hess_eq S hz])
  rw [finrank_M5] at key
  exact key

theorem dim_bound (h2 : (2 : F) ≠ 0) : 25 ≤ Fintype.card ι + finrank F (K S) := by
  have key := krylov_bound S.b S.c S.D (hQ0 S) (hQ1 S) (hQ2 S) h2 (hb S (z := 0) (zero_mem _))
    (hc S (z := 0) (zero_mem _)) (κ := Fin 0) Fin.elim0 Fin.elim0
    (fun a _ => Subsingleton.elim _ _)
  rw [finrank_M5] at key
  simp only [Fintype.card_fin, add_zero] at key
  exact key

/-- In the Lagrangian and in the codimension-one case, the cubic coefficient vanishes on the
kernel of a bilinear form. -/
theorem exists_lam5 (h2 : (2 : F) ≠ 0) (hdim : Fintype.card ι + finrank F (K S) ≤ 26) :
    ∃ lam : M5 F →ₗ[F] M5 F →ₗ[F] F, ∀ z ∈ K S, ∀ y, lam z y = 0 → c3 z y = 0 := by
  obtain ⟨lam, hlam⟩ := exists_lam S.b S.c S.D (hQ0 S) (hQ1 S) (hQ2 S) h2
    (by rw [finrank_M5]; exact hdim)
  refine ⟨lam, fun z hz y hl => ?_⟩
  obtain ⟨w, hbw, hcw⟩ := hlam z (hb S hz) (hc S hz) y hl
  rw [c3_eq S hz]
  exact pointwise_cubic_5 S.b S.c S.D (hQ1 S) (hQ2 S) h2 (hb S hz) (hc S hz) hbw hcw

/-- A pattern among the pivots with a nonsingular integer Gram matrix forces a rank bound. -/
theorem pattern_rank (h2 : (2 : F) ≠ 0) {κ : Type} [Fintype κ] [DecidableEq κ]
    (P : Cell 5 → Prop) [DecidablePred P] {ρ γ : Equiv.Perm (Fin 5)}
    (hemb : ∀ p, P p → (ρ p.1, γ p.2) ∈ pivots (K S)) (Pc Qc : κ → Cell 5) (Gz : κ → κ → ℤ)
    (hG : ∀ i j, Δ (Pc i) (Δ (Qc j) permanent) (Ind ℤ P) = Gz i j)
    (hdet : (Matrix.of fun i j => ((Gz i j : ℤ) : F)).det ≠ 0) :
    25 + Fintype.card κ ≤ Fintype.card ι + finrank F (K S) := by
  obtain ⟨z, hz, hfz⟩ := pattern_minor (K S) P ρ γ hemb Pc Qc Gz hG hdet
  exact rank_bound S h2 hz _ _ hfz

include S in
/-- The Schur data of a regular representation of `perm₅` has `h ≥ 17`. -/
theorem card_ge_17 (h2 : (2 : F) ≠ 0) : 17 ≤ Fintype.card ι := by
  by_contra hlt
  have hh : Fintype.card ι ≤ 16 := by omega
  have hdim := dim_bound S h2
  have hds : finrank F (K S) ≤ (pivots (K S)).card := finrank_le_card_pivots (K S)
  have hgrad : ∀ z ∈ K S, ∀ p, Δ p permanent z = 0 := fun z hz p => (grad_zero S hz p).1
  have hP4 : ¬Emb (Pdiag 4) (pivots (K S)) := by
    rintro ⟨ρ, γ, hemb⟩
    exact pattern_grad (K S) (Pdiag 4) ρ γ hemb hgrad (4, 4) w4
  by_cases h14 : 14 ≤ (pivots (K S)).card
  · rcases emb14 _ h14 with h | ⟨h15, ⟨ρ, γ, hemb⟩ | ⟨ρ, γ, hemb⟩⟩
    · exact hP4 h
    · have := pattern_rank S h2 P8R (fun p hp => hemb p (P8R_sub p hp)) PcR8 QcR8
        (gBlock B8) w8R (det_gB8 h2)
      simp only [Fintype.card_sum, Fintype.card_fin] at this
      omega
    · have := pattern_rank S h2 (PT P8R) (fun p hp => hemb p (P8R_sub _ hp)) (swapC PcR8)
        (swapC QcR8) (gBlock B8) w8C (det_gB8 h2)
      simp only [Fintype.card_sum, Fintype.card_fin] at this
      omega
  by_cases h13 : 13 ≤ (pivots (K S)).card
  · rcases emb13 _ h13 with h | ⟨ρ, γ, hemb⟩ | ⟨ρ, γ, hemb⟩ | ⟨ρ, γ, hemb⟩ | ⟨ρ, γ, hemb⟩
    · exact hP4 h
    · have := pattern_rank S h2 P12 hemb PcR QcR (gBlock B1) w12R (det_gB1 h2)
      simp only [Fintype.card_sum, Fintype.card_fin] at this
      omega
    · have := pattern_rank S h2 (PT P12) hemb (swapC PcR) (swapC QcR) (gBlock B1) w12C
        (det_gB1 h2)
      simp only [Fintype.card_sum, Fintype.card_fin] at this
      omega
    · have := pattern_rank S h2 PK hemb PcK QcK (gBlock B2) wKR (det_gB2 h2)
      simp only [Fintype.card_sum, Fintype.card_fin] at this
      omega
    · have := pattern_rank S h2 (PT PK) hemb (swapC PcK) (swapC QcK) (gBlock B2) wKC
        (det_gB2 h2)
      simp only [Fintype.card_sum, Fintype.card_fin] at this
      omega
  by_cases h11 : 11 ≤ (pivots (K S)).card
  · obtain ⟨ρ, γ, hemb⟩ := emb_diag (pivots (K S)) 3 (by norm_num) (by omega)
    have := pattern_rank S h2 (Pdiag 3) hemb Pc4 Qc4 g4 w3 det_g4
    simp only [Fintype.card_fin] at this
    omega
  · obtain ⟨ρ, γ, hemb⟩ := emb_diag (pivots (K S)) 2 (by norm_num) (by omega)
    obtain ⟨lam, hlam⟩ := exists_lam5 S h2 (by omega)
    obtain ⟨ℓ, hℓ⟩ := pattern_hyperplane (K S) (Pdiag 2) ρ γ hemb lam hlam
    exact no_hyperplane ℓ hℓ

end Schur

/-- **Main theorem.** Let `F` be an infinite field of characteristic `≠ 2`. If
`det (A₀ + A₁(X)) = perm₅(X)` for an affine-linear `m × m` matrix with `rank A₀ = m - 1`
(a *regular* determinantal representation), then `m ≥ 18`. -/
theorem rdc_perm5_ge_18 [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : M5 F →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hdet : ∀ X : M5 F, (A₀ + A₁ X).det = X.permanent) (hreg : A₀.rank + 1 = m) :
    18 ≤ m := by
  obtain ⟨ι, _, _, hcard, ⟨S⟩⟩ := schur_normal_form (by norm_num) A₀ A₁ hdet hreg
  have := card_ge_17 S h2
  omega

/-- Scaled version: `det (A₀ + A₁ X) = c · perm₅ X` with `c ≠ 0` (e.g. `c = -1`). -/
theorem rdc_perm5_ge_18_scaled [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : M5 F →ₗ[F] Matrix (Fin m) (Fin m) F)
    (c : F) (hc : c ≠ 0)
    (hdet : ∀ X : M5 F, (A₀ + A₁ X).det = c * X.permanent) (hreg : A₀.rank + 1 = m) :
    18 ≤ m := by
  have hm : 0 < m := by
    by_contra h
    have h0 : m = 0 := by omega
    subst h0
    have := hdet 0
    simp at this
  let i0 : Fin m := ⟨0, hm⟩
  let Dg : Matrix (Fin m) (Fin m) F := diagonal (fun i => if i = i0 then c⁻¹ else 1)
  have hD : Dg.det = c⁻¹ := by simp [Dg, det_diagonal]
  apply rdc_perm5_ge_18 h2 (Dg * A₀) ((LinearMap.mulLeft F Dg).comp A₁)
  · intro X
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← mul_add, det_mul, hD, hdet, inv_mul_cancel_left₀ hc]
  · rw [rank_mul_eq_right_of_isUnit_det _ _ (by rw [hD]; exact (inv_ne_zero hc).isUnit)]
    exact hreg

/-- The main theorem with the linear part given by its 25 coefficient matrices. -/
theorem rdc_perm5_ge_18' [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (B : Fin 5 → Fin 5 → Matrix (Fin m) (Fin m) F)
    (hdet : ∀ X : Matrix (Fin 5) (Fin 5) F,
      (A₀ + ∑ i, ∑ j, X i j • B i j).det = X.permanent)
    (hreg : A₀.rank + 1 = m) : 18 ≤ m := by
  let A₁ : M5 F →ₗ[F] Matrix (Fin m) (Fin m) F :=
    { toFun := fun X => ∑ i, ∑ j, X i j • B i j
      map_add' := fun X Y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun s X => by simp [mul_smul, Finset.smul_sum] }
  exact rdc_perm5_ge_18 h2 A₀ A₁ hdet hreg

/-- The complex case: `rdc_ℂ(perm₅) ≥ 18`. -/
theorem rdc_perm5_complex {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℂ)
    (B : Fin 5 → Fin 5 → Matrix (Fin m) (Fin m) ℂ)
    (hdet : ∀ X : Matrix (Fin 5) (Fin 5) ℂ,
      (A₀ + ∑ i, ∑ j, X i j • B i j).det = X.permanent)
    (hreg : A₀.rank + 1 = m) : 18 ≤ m :=
  rdc_perm5_ge_18' (by norm_num) A₀ B hdet hreg

/-- The earlier, weaker bound, kept for reference. -/
theorem rdc_perm5_ge_17 [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : M5 F →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hdet : ∀ X : M5 F, (A₀ + A₁ X).det = X.permanent) (hreg : A₀.rank + 1 = m) :
    17 ≤ m := by
  have := rdc_perm5_ge_18 h2 A₀ A₁ hdet hreg
  omega

end Perm5
