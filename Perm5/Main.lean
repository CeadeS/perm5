/-
Main theorem for `n = 5`: every regular determinantal representation of the 5×5 permanent
over an infinite field of characteristic ≠ 2 has size at least 20.
-/
import PermN.Schur
import PermN.ABP
import PermN.Symm
import PermN.SymmSchur
import PermN.Hyperbolic
import Perm5.Witness2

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
theorem rank_bound (h2 : (2 : F) ≠ 0) {N : ℕ} (hN : Budget5 S.b S.c S.D N) {z : M5 F} (hz : z ∈ K S) {κ : Type} [Fintype κ]
    [DecidableEq κ] (Pc Qc : κ → Cell 5)
    (hdet : (Matrix.of fun i j => Δ (Pc i) (Δ (Qc j) permanent) z).det ≠ 0) :
    25 + Fintype.card κ ≤ N + finrank F (K S) := by
  have key := krylov_bound_B S.b S.c S.D (hQ2 S) h2 (hb S hz) (hc S hz)
    (fun i => E (Pc i)) (fun j => E (Qc j))
    (hN.lin _ (hb S hz) (hc S hz) κ (fun i => E (Pc i))) (by
      intro a ha
      apply Matrix.eq_zero_of_vecMul_eq_zero hdet
      funext j
      simp only [vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← ha j]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hess_eq S hz])
  rw [finrank_M5] at key
  exact key

theorem dim_bound (h2 : (2 : F) ≠ 0) {N : ℕ} (hN : Budget5 S.b S.c S.D N) : 25 ≤ N + finrank F (K S) := by
  have key := krylov_bound_B S.b S.c S.D (hQ2 S) h2 (hb S (z := 0) (zero_mem _))
    (hc S (z := 0) (zero_mem _)) (κ := Fin 0) Fin.elim0 Fin.elim0
    (hN.lin _ (hb S (z := 0) (zero_mem _)) (hc S (z := 0) (zero_mem _)) (Fin 0) Fin.elim0)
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
theorem pattern_rank (h2 : (2 : F) ≠ 0) {N : ℕ} (hN : Budget5 S.b S.c S.D N) {κ : Type} [Fintype κ] [DecidableEq κ]
    (P : Cell 5 → Prop) [DecidablePred P] {ρ γ : Equiv.Perm (Fin 5)}
    (hemb : ∀ p, P p → (ρ p.1, γ p.2) ∈ pivots (K S)) (Pc Qc : κ → Cell 5) (Gz : κ → κ → ℤ)
    (hG : ∀ i j, Δ (Pc i) (Δ (Qc j) permanent) (Ind ℤ P) = Gz i j)
    (hdet : (Matrix.of fun i j => ((Gz i j : ℤ) : F)).det ≠ 0) :
    25 + Fintype.card κ ≤ N + finrank F (K S) := by
  obtain ⟨z, hz, hfz⟩ := pattern_minor (K S) P ρ γ hemb Pc Qc Gz hG hdet
  exact rank_bound S h2 hN hz _ _ hfz

/-- At a pattern among the pivots there is a subspace of codimension at most `h + d - 25`,
inside the kernel of the Hessian, on which the cubic coefficient vanishes. -/
theorem codim_of_emb (h2 : (2 : F) ≠ 0) {N : ℕ} (hN : Budget5 S.b S.c S.D N) (P : Cell 5 → Prop) [DecidablePred P]
    (hemb : Emb P (pivots (K S))) :
    CodimData (N + finrank F (K S) - 25) (Ind F P) := by
  obtain ⟨ρ, γ, hemb⟩ := hemb
  obtain ⟨q, L, hrank, hL⟩ := exists_codim_map_B S.b S.c S.D hN.id
  refine pattern_codim (K S) P ρ γ hemb L _ (fun z hz => ?_) (fun z hz y hy => ?_)
    (fun z hz y hy p => ?_)
  · have h1 : finrank F (LinearMap.range (L z)) + finrank F (M5 F)
        ≤ N + finrank F (K S) := hrank z (hb S hz) (hc S hz)
    rw [finrank_M5] at h1
    omega
  · obtain ⟨w, hbw, hcw⟩ := hL z y hy
    rw [c3_eq S hz]
    exact pointwise_cubic_5 S.b S.c S.D (hQ1 S) (hQ2 S) h2 (hb S hz) (hc S hz) hbw hcw
  · obtain ⟨w, hbw, hcw⟩ := hL z y hy
    exact hessRow_eq_zero S.b S.c S.D 2 (fun p q => hess_eq S hz p q)
      (fun y y' => pol2 S.b S.c S.D (hQ2 S) (hb S hz) (hc S hz) h2 y y') hbw hcw p

/-- The same for a transposed pattern. -/
theorem codim_of_embT (h2 : (2 : F) ≠ 0) {N : ℕ} (hN : Budget5 S.b S.c S.D N) (P : Cell 5 → Prop) [DecidablePred P]
    (hemb : Emb (PT P) (pivots (K S))) :
    CodimData (N + finrank F (K S) - 25) (Ind F P) := by
  have h := codim_of_emb S h2 hN (PT P) hemb
  rw [Ind_PT] at h
  exact h.transpose

include S in
/-- The dimension bound `N` of the Schur data of `perm₅` is at least `19`. -/
theorem card_ge_19_B (h2 : (2 : F) ≠ 0) {N : ℕ} (hN : Budget5 S.b S.c S.D N) : 19 ≤ N := by
  by_contra hlt
  have hh : N ≤ 18 := by omega
  have hdim := dim_bound S h2 hN
  have hds : finrank F (K S) ≤ (pivots (K S)).card := finrank_le_card_pivots (K S)
  have hgrad : ∀ z ∈ K S, ∀ p, Δ p permanent z = 0 := fun z hz p => (grad_zero S hz p).1
  have hP4 : ¬Emb (Pdiag 4) (pivots (K S)) := by
    rintro ⟨ρ, γ, hemb⟩
    exact pattern_grad (K S) (Pdiag 4) ρ γ hemb hgrad (4, 4) w4
  by_cases h14 : 14 ≤ (pivots (K S)).card
  · rcases emb14 _ h14 with h | ⟨h15, ⟨ρ, γ, hemb⟩ | ⟨ρ, γ, hemb⟩⟩
    · exact hP4 h
    · have := pattern_rank S h2 hN R10 (fun p hp => hemb p (R10_sub p hp)) Pc10 Qc10
        (gBlock B10) w10R (det_gB10 h2)
      simp only [Fintype.card_sum, Fintype.card_fin] at this
      omega
    · have := pattern_rank S h2 hN (PT R10) (fun p hp => hemb p (R10_sub _ hp)) (swapC Pc10)
        (swapC Qc10) (gBlock B10) w10C (det_gB10 h2)
      simp only [Fintype.card_sum, Fintype.card_fin] at this
      omega
  by_cases h13 : 13 ≤ (pivots (K S)).card
  · rcases emb13 _ h13 with h | ⟨ρ, γ, hemb⟩ | ⟨ρ, γ, hemb⟩ | ⟨ρ, γ, hemb⟩ | ⟨ρ, γ, hemb⟩
    · exact hP4 h
    · have := pattern_rank S h2 hN R8a (fun p hp => hemb p (R8a_sub p hp)) Pc8 Qc8
        (gBlock B8a) w8aR (det_gB8a h2)
      simp only [Fintype.card_sum, Fintype.card_fin] at this
      omega
    · have := pattern_rank S h2 hN (PT R8a) (fun p hp => hemb p (R8a_sub _ hp)) (swapC Pc8)
        (swapC Qc8) (gBlock B8a) w8aC (det_gB8a h2)
      simp only [Fintype.card_sum, Fintype.card_fin] at this
      omega
    · have := pattern_rank S h2 hN R8k (fun p hp => hemb p (R8k_sub p hp)) Pc8 Qc8
        (gBlock B8k) w8kR (det_gB8k h2)
      simp only [Fintype.card_sum, Fintype.card_fin] at this
      omega
    · have := pattern_rank S h2 hN (PT R8k) (fun p hp => hemb p (R8k_sub _ hp)) (swapC Pc8)
        (swapC Qc8) (gBlock B8k) w8kC (det_gB8k h2)
      simp only [Fintype.card_sum, Fintype.card_fin] at this
      omega
  have rk51 : Emb MK51 (pivots (K S)) → False := by
    rintro ⟨ρ, γ, hemb⟩
    have := pattern_rank S h2 hN MK51 hemb Pc51 Qc51 (gBlock B1) w51R (det_gB1 h2)
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega
  have rk51T : Emb (PT MK51) (pivots (K S)) → False := by
    rintro ⟨ρ, γ, hemb⟩
    have := pattern_rank S h2 hN (PT MK51) hemb (swapC Pc51) (swapC Qc51) (gBlock B1) w51C
      (det_gB1 h2)
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega
  by_cases h11 : 11 ≤ (pivots (K S)).card
  · have hc5 : N + finrank F (K S) - 25 ≤ 5 := by omega
    rcases emb11 _ h11 with h | (h | h) | (h | h) | (h | h) | (h | h)
    · exact hP4 h
    · exact rk51 h
    · exact no_z6 h2 ((codim_of_emb S h2 hN Pz6 h).mono hc5)
    · exact rk51T h
    · exact no_z6 h2 ((codim_of_embT S h2 hN Pz6 h).mono hc5)
    · exact rk51 h
    · obtain ⟨ρ, γ, hemb⟩ := h
      have := pattern_rank S h2 hN PKs hemb PcKs QcKs (gBlock B2) wKsR (det_gB2 h2)
      simp only [Fintype.card_sum, Fintype.card_fin] at this
      omega
    · exact rk51T h
    · obtain ⟨ρ, γ, hemb⟩ := h
      have := pattern_rank S h2 hN (PT PKs) hemb (swapC PcKs) (swapC QcKs) (gBlock B2) wKsC
        (det_gB2 h2)
      simp only [Fintype.card_sum, Fintype.card_fin] at this
      omega
  by_cases h3 : Emb (Pdiag 3) (pivots (K S))
  · obtain ⟨ρ, γ, hemb⟩ := h3
    have := pattern_rank S h2 hN (Pdiag 3) hemb Pc4 Qc4 g4 w3 det_g4
    simp only [Fintype.card_fin] at this
    omega
  by_cases h10 : 10 ≤ (pivots (K S)).card
  · have hc3 : N + finrank F (K S) - 25 ≤ 3 := by omega
    rcases emb10 _ h10 h3 with h | h
    · exact no_F34 h2 ((codim_of_emb S h2 hN PF34 h).mono hc3)
    · exact no_F34 h2 ((codim_of_embT S h2 hN PF34 h).mono hc3)
  · have hm := emb_diag (pivots (K S)) 2 (by norm_num) (by omega)
    exact no_diag2 ((codim_of_emb S h2 hN (Pdiag 2) hm).mono (by omega))

/-- The polarized identities at a point of the endpoint kernel. -/
theorem hpolK (h2 : (2 : F) ≠ 0) (z : M5 F) (hbz : S.b z = 0) (hcz : S.c z = 0) :
    ∀ k, k ≤ 2 → ∀ y y' : M5 F,
      tri (S.b y) (S.D z ^ k) (S.c y') + tri (S.b y') (S.D z ^ k) (S.c y) = 0 := by
  intro k hk y y'
  interval_cases k
  · have := pol0 S.b S.c (hQ0 S) y y'
    simpa [tri] using this
  · have := pol1 S.b S.c S.D (hQ1 S) hbz hcz y y'
    simpa using this
  · exact pol2 S.b S.c S.D (hQ2 S) hbz hcz h2 y y'

include S in
/-- The Schur data of a regular representation of `perm₅` has `h ≥ 19`. -/
theorem card_ge_19 (h2 : (2 : F) ≠ 0) : 19 ≤ Fintype.card ι :=
  card_ge_19_B S h2 (budget5_ord S.b S.c S.D (hpolK S h2))

end Schur

/-- **Main theorem.** Let `F` be an infinite field of characteristic `≠ 2`. If
`det (A₀ + A₁(X)) = perm₅(X)` for an affine-linear `m × m` matrix with `rank A₀ = m - 1`
(a *regular* determinantal representation), then `m ≥ 20`. -/
theorem rdc_perm5_ge_20 [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : M5 F →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hdet : ∀ X : M5 F, (A₀ + A₁ X).det = X.permanent) (hreg : A₀.rank + 1 = m) :
    20 ≤ m := by
  obtain ⟨ι, _, _, hcard, ⟨S⟩⟩ := schur_normal_form (by norm_num) A₀ A₁ hdet hreg
  have := card_ge_19 S h2
  omega

/-- Scaled version: `det (A₀ + A₁ X) = c · perm₅ X` with `c ≠ 0` (e.g. `c = -1`). -/
theorem rdc_perm5_ge_20_scaled [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : M5 F →ₗ[F] Matrix (Fin m) (Fin m) F)
    (c : F) (hc : c ≠ 0)
    (hdet : ∀ X : M5 F, (A₀ + A₁ X).det = c * X.permanent) (hreg : A₀.rank + 1 = m) :
    20 ≤ m := by
  have hm : 0 < m := by
    by_contra h
    have h0 : m = 0 := by omega
    subst h0
    have := hdet 0
    simp at this
  let i0 : Fin m := ⟨0, hm⟩
  let Dg : Matrix (Fin m) (Fin m) F := diagonal (fun i => if i = i0 then c⁻¹ else 1)
  have hD : Dg.det = c⁻¹ := by simp [Dg, det_diagonal]
  apply rdc_perm5_ge_20 h2 (Dg * A₀) ((LinearMap.mulLeft F Dg).comp A₁)
  · intro X
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← mul_add, det_mul, hD, hdet, inv_mul_cancel_left₀ hc]
  · rw [rank_mul_eq_right_of_isUnit_det _ _ (by rw [hD]; exact (inv_ne_zero hc).isUnit)]
    exact hreg

/-- The main theorem with the linear part given by its 25 coefficient matrices. -/
theorem rdc_perm5_ge_20' [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (B : Fin 5 → Fin 5 → Matrix (Fin m) (Fin m) F)
    (hdet : ∀ X : Matrix (Fin 5) (Fin 5) F,
      (A₀ + ∑ i, ∑ j, X i j • B i j).det = X.permanent)
    (hreg : A₀.rank + 1 = m) : 20 ≤ m := by
  let A₁ : M5 F →ₗ[F] Matrix (Fin m) (Fin m) F :=
    { toFun := fun X => ∑ i, ∑ j, X i j • B i j
      map_add' := fun X Y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun s X => by simp [mul_smul, Finset.smul_sum] }
  exact rdc_perm5_ge_20 h2 A₀ A₁ hdet hreg

/-- The complex case: `rdc_ℂ(perm₅) ≥ 20`. -/
theorem rdc_perm5_complex {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℂ)
    (B : Fin 5 → Fin 5 → Matrix (Fin m) (Fin m) ℂ)
    (hdet : ∀ X : Matrix (Fin 5) (Fin 5) ℂ,
      (A₀ + ∑ i, ∑ j, X i j • B i j).det = X.permanent)
    (hreg : A₀.rank + 1 = m) : 20 ≤ m :=
  rdc_perm5_ge_20' (by norm_num) A₀ B hdet hreg

/-- The earlier, weaker bounds, kept for reference. -/
theorem rdc_perm5_ge_18 [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : M5 F →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hdet : ∀ X : M5 F, (A₀ + A₁ X).det = X.permanent) (hreg : A₀.rank + 1 = m) :
    18 ≤ m := by
  have := rdc_perm5_ge_20 h2 A₀ A₁ hdet hreg
  omega

theorem rdc_perm5_ge_17 [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : M5 F →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hdet : ∀ X : M5 F, (A₀ + A₁ X).det = X.permanent) (hreg : A₀.rank + 1 = m) :
    17 ≤ m := by
  have := rdc_perm5_ge_20 h2 A₀ A₁ hdet hreg
  omega

/-- **Branching programs.** Every algebraic branching program (not necessarily layered,
with affine edge labels) that computes `perm₅` has at least 21 vertices. -/
theorem abp_perm5_ge_21 [Infinite F] (h2 : (2 : F) ≠ 0) {s : ℕ} (hs : 2 ≤ s)
    (P : ABP (M5 F) F s) (heval : ∀ X : M5 F, P.eval hs X = X.permanent) : 21 ≤ s := by
  obtain ⟨m, A₀, A₁, rfl, hdet, hreg⟩ :=
    P.exists_regular_det hs (by rw [heval, Matrix.permanent_zero])
  have := rdc_perm5_ge_20_scaled h2 A₀ A₁ ((-1) ^ m) (pow_ne_zero m (by simp))
    (fun X => by rw [hdet, heval]) hreg
  omega

/-- **Symmetric representations.** A regular determinantal representation of `perm₅` by
symmetric matrices has size at least `39`. -/
theorem rsdc_perm5_ge_39 [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : M5 F →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ X, (A₁ X)ᵀ = A₁ X)
    (hdet : ∀ X : M5 F, (A₀ + A₁ X).det = X.permanent) (hreg : A₀.rank + 1 = m) :
    39 ≤ m := by
  obtain ⟨ι, _, _, hcard, S, M, hM, hinj, hcM, hDM⟩ :=
    symm_schur_normal_form (V := M5 F) (d := 5) h2 (by norm_num)
      (fun X : M5 F => X.permanent) (fun t X => by rw [permanent_smul]; simp)
      A₀ A₁ hsym₀ hsym₁ hdet hreg
  let S' : SchurData 5 F ι := ⟨S.b, S.c, S.D, S.hlow, S.htop⟩
  have := card_ge_19_B S' h2
    (budget5_sym S'.b S'.c S'.D M hcM hDM h2 hM hinj (hpolK S' h2))
  omega

end Perm5
