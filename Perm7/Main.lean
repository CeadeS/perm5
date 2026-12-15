/-
Main theorem for `n = 7`: every regular determinantal representation of the 7×7 permanent
over an infinite field of characteristic ≠ 2 has size at least 26.
-/
import PermN.Schur
import PermN.ABP
import PermN.Symm
import PermN.SymmSchur
import PermN.General
import Perm7.Links

open Matrix Module Polynomial PermN

namespace Perm7

/-- 7×7 matrices. -/
abbrev M7 (F : Type*) := Mn 7 F

variable {F : Type*} [Field F]

section Schur

variable {ι : Type} [Fintype ι] [DecidableEq ι] (S : SchurData 7 F ι)

theorem hlow : ∀ k, k ≤ 4 → ∀ y, tri (S.b y) (S.D y ^ k) (S.c y) = 0 := fun k hk y =>
  S.hlow k (by omega) y

theorem htop : ∀ y : M7 F, tri (S.b y) (S.D y ^ (4 + 1)) (S.c y) = y.permanent := fun y =>
  S.htop y

theorem hQ0 : ∀ y, S.b y ⬝ᵥ S.c y = 0 := fun y => by
  simpa using S.hlow 0 (by norm_num) y

theorem hQ1 : ∀ y, tri (S.b y) (S.D y) (S.c y) = 0 := fun y => by
  simpa [tri] using S.hlow 1 (by norm_num) y

theorem hQ2 : ∀ y, tri (S.b y) (S.D y ^ 2) (S.c y) = 0 := fun y =>
  S.hlow 2 (by norm_num) y

/-- The endpoint kernel `K = ker b ∩ ker c`. -/
def K : Submodule F (M7 F) := LinearMap.ker S.b ⊓ LinearMap.ker S.c

theorem hb {z : M7 F} (hz : z ∈ K S) : S.b z = 0 := LinearMap.mem_ker.mp hz.1
theorem hc {z : M7 F} (hz : z ∈ K S) : S.c z = 0 := LinearMap.mem_ker.mp hz.2

variable [Infinite F]

theorem grad_zero {z : M7 F} (hz : z ∈ K S) (p : Cell 7) : Δ p permanent z = 0 :=
  (grad_zero_gen S.b S.c S.D (hb S hz) (hc S hz) (htop S) p).1

theorem hess_eq {z : M7 F} (hz : z ∈ K S) (p q : Cell 7) :
    Δ p (Δ q permanent) z
      = tri (S.b (E p)) (S.D z ^ 5) (S.c (E q)) + tri (S.b (E q)) (S.D z ^ 5) (S.c (E p)) :=
  hess_eq_gen S.b S.c S.D (hb S hz) (hc S hz) (htop S) p q

theorem hpol {z : M7 F} (hz : z ∈ K S) : ∀ k, k ≤ 4 → ∀ y y' : M7 F,
    tri (S.b y) (S.D z ^ k) (S.c y') + tri (S.b y') (S.D z ^ k) (S.c y) = 0 := fun k hk y y' =>
  pol_gen S.b S.c S.D (hb S hz) (hc S hz) (hlow S) k hk y y'

theorem finrank_M7 : finrank F (M7 F) = 49 := by
  simp [Module.finrank_matrix]

/-- The Krylov inequality with a Hessian minor. -/
theorem rank_bound {N : ℕ} (hN : Budget7 S.b S.c S.D N) {z : M7 F} (hz : z ∈ K S) {κ : Type} [Fintype κ]
    [DecidableEq κ] (Pc Qc : κ → Cell 7)
    (hdet : (Matrix.of fun i j => Δ (Pc i) (Δ (Qc j) permanent) z).det ≠ 0) :
    49 + 2 * Fintype.card κ ≤ N + finrank F (K S) := by
  have key := krylov_bound_7_B S.b S.c S.D (hpol S hz)
    (fun i => E (Pc i)) (fun j => E (Qc j))
    (hN.lin _ (hb S hz) (hc S hz) κ (fun i => E (Pc i))) (by
      intro a ha
      apply Matrix.eq_zero_of_vecMul_eq_zero hdet
      funext j
      simp only [vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← ha j]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hess_eq S hz])
  rw [finrank_M7] at key
  exact key

theorem dim_bound {N : ℕ} (hN : Budget7 S.b S.c S.D N) : 49 ≤ N + finrank F (K S) := by
  have key : finrank F (M7 F) + 2 * Fintype.card (Fin 0)
      ≤ N + finrank F (K S) :=
    krylov_bound_7_B S.b S.c S.D (hpol S (z := 0) (zero_mem _)) (κ := Fin 0)
      Fin.elim0 Fin.elim0
      (hN.lin _ (hb S (z := 0) (zero_mem _)) (hc S (z := 0) (zero_mem _)) (Fin 0) Fin.elim0)
      (fun a _ => Subsingleton.elim _ _)
  rw [finrank_M7] at key
  simp only [Fintype.card_fin, mul_zero, add_zero] at key
  exact key

/-- A pattern among the pivots with a nonsingular integer Gram matrix forces a rank bound. -/
theorem pattern_rank {N : ℕ} (hN : Budget7 S.b S.c S.D N) {κ : Type} [Fintype κ] [DecidableEq κ]
    (P : Cell 7 → Prop) [DecidablePred P] {ρ γ : Equiv.Perm (Fin 7)}
    (hemb : ∀ p, P p → (ρ p.1, γ p.2) ∈ pivots (K S)) (Pc Qc : κ → Cell 7) (Gz : κ → κ → ℤ)
    (hG : ∀ i j, Δ (Pc i) (Δ (Qc j) permanent) (Ind ℤ P) = Gz i j)
    (hdet : (Matrix.of fun i j => ((Gz i j : ℤ) : F)).det ≠ 0) :
    49 + 2 * Fintype.card κ ≤ N + finrank F (K S) := by
  obtain ⟨z, hz, hfz⟩ := pattern_minor (K S) P ρ γ hemb Pc Qc Gz hG hdet
  exact rank_bound S hN hz _ _ hfz

/-- At a pattern among the pivots there is a subspace of codimension at most `h + d - 49`,
inside the kernel of the Hessian, on which the cubic coefficient vanishes. -/
theorem codim_of_emb (h2 : (2 : F) ≠ 0) {N : ℕ} (hN : Budget7 S.b S.c S.D N) (P : Cell 7 → Prop) [DecidablePred P]
    (hemb : Emb P (pivots (K S))) :
    CodimData (N + finrank F (K S) - 49) (Ind F P) := by
  obtain ⟨ρ, γ, hemb⟩ := hemb
  obtain ⟨q, L, hrank, hL⟩ := exists_codim_map_B S.b S.c S.D hN.id
  refine pattern_codim (K S) P ρ γ hemb L _ (fun z hz => ?_) (fun z hz y hy => ?_)
    (fun z hz y hy p => ?_)
  · have h1 : finrank F (LinearMap.range (L z)) + finrank F (M7 F)
        ≤ N + finrank F (K S) := hrank z (hb S hz) (hc S hz)
    rw [finrank_M7] at h1
    omega
  · obtain ⟨w, hbw, hcw⟩ := hL z y hy
    rw [c3_eq_gen S.b S.c S.D (hb S hz) (hc S hz) (htop S)]
    exact pointwise_cubic_gen S.b S.c S.D (hb S hz) (hc S hz) (hlow S) 2 rfl h2 hbw hcw
  · obtain ⟨w, hbw, hcw⟩ := hL z y hy
    exact hessRow_eq_zero S.b S.c S.D 4
      (fun p q => hess_eq_gen S.b S.c S.D (hb S hz) (hc S hz) (htop S) p q)
      (fun y y' => hpol S hz 4 (le_refl 4) y y') hbw hcw p

/-- The same for a transposed pattern. -/
theorem codim_of_embT (h2 : (2 : F) ≠ 0) {N : ℕ} (hN : Budget7 S.b S.c S.D N) (P : Cell 7 → Prop) [DecidablePred P]
    (hemb : Emb (PT P) (pivots (K S))) :
    CodimData (N + finrank F (K S) - 49) (Ind F P) := by
  have h := codim_of_emb S h2 hN (PT P) hemb
  rw [Ind_PT] at h
  exact h.transpose

include S in
/-- The dimension bound `N` of the Schur data of `perm₇` is at least `25`. -/
theorem card_ge_25_B (h2 : (2 : F) ≠ 0) {N : ℕ} (hN : Budget7 S.b S.c S.D N) : 25 ≤ N := by
  by_contra hlt
  have hh : N ≤ 24 := by omega
  have hdim := dim_bound S hN
  have hds : finrank F (K S) ≤ (pivots (K S)).card := finrank_le_card_pivots (K S)
  have hgrad : ∀ z ∈ K S, ∀ p, Δ p permanent z = 0 := fun z hz p => grad_zero S hz p
  have hP6 : ¬Emb (Pdiag 6) (pivots (K S)) := by
    rintro ⟨ρ, γ, hemb⟩
    exact pattern_grad (K S) (Pdiag 6) ρ γ hemb hgrad (6, 6) w6
  have hle35 : (pivots (K S)).card ≤ 35 := by
    by_contra hgt
    exact hP6 (emb_diag (pivots (K S)) 6 (by norm_num) (by omega))
  by_cases h33 : 33 ≤ (pivots (K S)).card
  · rcases emb33 _ h33 with h | ⟨ρ, γ, hemb⟩ | ⟨ρ, γ, hemb⟩
    · exact hP6 h
    · have := pattern_rank S hN MK71 hemb Pc71 Qc71 (gBlock B1) w71R (det_gB1 h2)
      simp only [Fintype.card_sum, Fintype.card_fin] at this
      omega
    · have := pattern_rank S hN (PT MK71) hemb (swapC Pc71) (swapC Qc71) (gBlock B1) w71C
        (det_gB1 h2)
      simp only [Fintype.card_sum, Fintype.card_fin] at this
      omega
  by_cases h5 : Emb (Pdiag 5) (pivots (K S))
  · obtain ⟨ρ, γ, hemb⟩ := h5
    have := pattern_rank S hN (Pdiag 5) hemb Pc4 Qc4 g4 w5 det_g4
    simp only [Fintype.card_fin] at this
    omega
  by_cases h28 : 28 ≤ (pivots (K S)).card
  · obtain ⟨hle, h⟩ := emb28 _ h28 h5
    have hc3 : N + finrank F (K S) - 49 ≤ 3 := by omega
    rcases h with h | h
    · exact no_F34 h2 ((codim_of_emb S h2 hN PF34 h).mono hc3)
    · exact no_F34 h2 ((codim_of_embT S h2 hN PF34 h).mono hc3)
  · have hm := emb_diag (pivots (K S)) 4 (by norm_num) (by omega)
    exact no_diag4 ((codim_of_emb S h2 hN (Pdiag 4) hm).mono (by omega))

/-- The polarized identities at a point of the endpoint kernel. -/
theorem hpolK (z : M7 F) (hbz : S.b z = 0) (hcz : S.c z = 0) :
    ∀ k, k ≤ 4 → ∀ y y' : M7 F,
      tri (S.b y) (S.D z ^ k) (S.c y') + tri (S.b y') (S.D z ^ k) (S.c y) = 0 :=
  hpol S (z := z) ⟨LinearMap.mem_ker.mpr hbz, LinearMap.mem_ker.mpr hcz⟩

include S in
/-- The Schur data of a regular representation of `perm₇` has `h ≥ 25`. -/
theorem card_ge_25 (h2 : (2 : F) ≠ 0) : 25 ≤ Fintype.card ι :=
  card_ge_25_B S h2 (budget7_ord S.b S.c S.D (hpolK S))

end Schur

/-- **Main theorem.** Let `F` be an infinite field of characteristic `≠ 2`. If
`det (A₀ + A₁(X)) = perm₇(X)` for an affine-linear `m × m` matrix with `rank A₀ = m - 1`
(a *regular* determinantal representation), then `m ≥ 26`. -/
theorem rdc_perm7_ge_26 [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : M7 F →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hdet : ∀ X : M7 F, (A₀ + A₁ X).det = X.permanent) (hreg : A₀.rank + 1 = m) :
    26 ≤ m := by
  obtain ⟨ι, _, _, hcard, ⟨S⟩⟩ := schur_normal_form (by norm_num) A₀ A₁ hdet hreg
  have := card_ge_25 S h2
  omega

/-- Scaled version: `det (A₀ + A₁ X) = c · perm₇ X` with `c ≠ 0` (e.g. `c = -1`). -/
theorem rdc_perm7_ge_26_scaled [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : M7 F →ₗ[F] Matrix (Fin m) (Fin m) F)
    (c : F) (hc : c ≠ 0)
    (hdet : ∀ X : M7 F, (A₀ + A₁ X).det = c * X.permanent) (hreg : A₀.rank + 1 = m) :
    26 ≤ m := by
  have hm : 0 < m := by
    by_contra h
    have h0 : m = 0 := by omega
    subst h0
    have := hdet 0
    simp at this
  let i0 : Fin m := ⟨0, hm⟩
  let Dg : Matrix (Fin m) (Fin m) F := diagonal (fun i => if i = i0 then c⁻¹ else 1)
  have hD : Dg.det = c⁻¹ := by simp [Dg, det_diagonal]
  apply rdc_perm7_ge_26 h2 (Dg * A₀) ((LinearMap.mulLeft F Dg).comp A₁)
  · intro X
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← mul_add, det_mul, hD, hdet, inv_mul_cancel_left₀ hc]
  · rw [rank_mul_eq_right_of_isUnit_det _ _ (by rw [hD]; exact (inv_ne_zero hc).isUnit)]
    exact hreg

/-- The main theorem with the linear part given by its 49 coefficient matrices. -/
theorem rdc_perm7_ge_26' [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (B : Fin 7 → Fin 7 → Matrix (Fin m) (Fin m) F)
    (hdet : ∀ X : Matrix (Fin 7) (Fin 7) F,
      (A₀ + ∑ i, ∑ j, X i j • B i j).det = X.permanent)
    (hreg : A₀.rank + 1 = m) : 26 ≤ m := by
  let A₁ : M7 F →ₗ[F] Matrix (Fin m) (Fin m) F :=
    { toFun := fun X => ∑ i, ∑ j, X i j • B i j
      map_add' := fun X Y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun s X => by simp [mul_smul, Finset.smul_sum] }
  exact rdc_perm7_ge_26 h2 A₀ A₁ hdet hreg

/-- The complex case: `rdc_ℂ(perm₇) ≥ 26`. -/
theorem rdc_perm7_complex {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℂ)
    (B : Fin 7 → Fin 7 → Matrix (Fin m) (Fin m) ℂ)
    (hdet : ∀ X : Matrix (Fin 7) (Fin 7) ℂ,
      (A₀ + ∑ i, ∑ j, X i j • B i j).det = X.permanent)
    (hreg : A₀.rank + 1 = m) : 26 ≤ m :=
  rdc_perm7_ge_26' (by norm_num) A₀ B hdet hreg

/-- **Branching programs.** Every algebraic branching program (not necessarily layered,
with affine edge labels) that computes `perm₇` has at least 27 vertices. -/
theorem abp_perm7_ge_27 [Infinite F] (h2 : (2 : F) ≠ 0) {s : ℕ} (hs : 2 ≤ s)
    (P : ABP (M7 F) F s) (heval : ∀ X : M7 F, P.eval hs X = X.permanent) : 27 ≤ s := by
  obtain ⟨m, A₀, A₁, rfl, hdet, hreg⟩ :=
    P.exists_regular_det hs (by rw [heval, Matrix.permanent_zero])
  have := rdc_perm7_ge_26_scaled h2 A₀ A₁ ((-1) ^ m) (pow_ne_zero m (by simp))
    (fun X => by rw [hdet, heval]) hreg
  omega

/-- **Symmetric representations.** A regular determinantal representation of `perm₇` by
symmetric matrices has size at least `51`. -/
theorem rsdc_perm7_ge_51 [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : M7 F →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ X, (A₁ X)ᵀ = A₁ X)
    (hdet : ∀ X : M7 F, (A₀ + A₁ X).det = X.permanent) (hreg : A₀.rank + 1 = m) :
    51 ≤ m := by
  obtain ⟨ι, _, _, hcard, S, M, hM, hinj, hcM, hDM⟩ :=
    symm_schur_normal_form (V := M7 F) (d := 7) h2 (by norm_num)
      (fun X : M7 F => X.permanent) (fun t X => by rw [permanent_smul]; simp)
      A₀ A₁ hsym₀ hsym₁ hdet hreg
  let S' : SchurData 7 F ι := ⟨S.b, S.c, S.D, S.hlow, S.htop⟩
  have := card_ge_25_B S' h2
    (budget7_sym S'.b S'.c S'.D M hcM hDM h2 hM hinj (hpolK S'))
  omega

end Perm7
