/-
Main theorem: every regular determinantal representation of the 5×5 permanent over an
infinite field of characteristic ≠ 2 has size at least 17.
-/
import Perm5.Schur
import Perm5.Krylov
import Perm5.Torus
import Perm5.Witness

open Matrix Module Polynomial

namespace Perm5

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

variable {ι : Type} [Fintype ι] [DecidableEq ι] (S : SchurData F ι)

/-- The endpoint kernel `K = ker b ∩ ker c`. -/
def SchurData.K : Submodule F (M5 F) := LinearMap.ker S.b ⊓ LinearMap.ker S.c

theorem SchurData.hb {z : M5 F} (hz : z ∈ S.K) : S.b z = 0 := LinearMap.mem_ker.mp hz.1
theorem SchurData.hc {z : M5 F} (hz : z ∈ S.K) : S.c z = 0 := LinearMap.mem_ker.mp hz.2

/-- The quadratic part `b(y) D(z)³ c(y)`. -/
def SchurData.G (z y : M5 F) : F := tri (S.b y) (S.D z ^ 3) (S.c y)

/-- The cubic part `b(y) (D(z)²D(y) + D(z)D(y)D(z) + D(y)D(z)²) c(y)`. -/
def SchurData.C3 (z y : M5 F) : F :=
  tri (S.b y) (S.D z ^ 2 * S.D y + S.D z * S.D y * S.D z + S.D y * S.D z ^ 2) (S.c y)

theorem perm_line {z : M5 F} (hz : z ∈ S.K) (y : M5 F) :
    ∃ g2 g3 : F, ∀ lam : F, permanent (z + lam • y)
      = lam ^ 2 * (S.G z y + lam * S.C3 z y + lam ^ 2 * g2 + lam ^ 3 * g3) :=
  ⟨_, _, fun lam => (S.h3 _).symm.trans (cubic_expand S.b S.c S.D (S.hb hz) (S.hc hz) y lam)⟩

variable [Infinite F]

/-- On `K` the gradient of the permanent vanishes. -/
theorem grad_zero {z : M5 F} (hz : z ∈ S.K) (p : Cell) :
    Δ p permanent z = 0 ∧ S.G z (E p) = 0 := by
  obtain ⟨g2, g3, hl⟩ := perm_line S hz (E p)
  obtain ⟨-, h1, h2, -⟩ := poly6 (permanent z) (Δ p permanent z) 0 0 (S.G z (E p))
    (S.C3 z (E p)) g2 g3 (fun x => by rw [← hl x, affEntry_permanent p z x]; ring)
  exact ⟨h1, h2.symm⟩

/-- On `K` the Hessian of the permanent is the polarisation of `b D(z)³ c`. -/
theorem hess_eq {z : M5 F} (hz : z ∈ S.K) (p q : Cell) :
    Δ p (Δ q permanent) z
      = tri (S.b (E p)) (S.D z ^ 3) (S.c (E q)) + tri (S.b (E q)) (S.D z ^ 3) (S.c (E p)) := by
  obtain ⟨g2, g3, hl⟩ := perm_line S hz (E p + E q)
  obtain ⟨-, -, h2, -⟩ := poly6 (permanent z) (Δ p permanent z + Δ q permanent z)
    (Δ p (Δ q permanent) z) 0 (S.G z (E p + E q)) (S.C3 z (E p + E q)) g2 g3
    (fun x => by
      rw [← hl x, smul_add, ← add_assoc, affEntry_permanent.two p q z x x]; ring)
  have hp := (grad_zero S hz p).2
  have hq := (grad_zero S hz q).2
  rw [h2]
  simp only [SchurData.G, map_add, tri_add_left, tri_add_right] at hp hq ⊢
  linear_combination hp + hq

/-- On `K` the third differences are given by the cubic part. -/
theorem third_eq {z : M5 F} (hz : z ∈ S.K) (p q r : Cell) :
    Δ p (Δ q (Δ r permanent)) z = S.C3 z (E p + E q + E r) := by
  obtain ⟨g2, g3, hl⟩ := perm_line S hz (E p + E q + E r)
  obtain ⟨-, -, -, h3⟩ := poly6 (permanent z)
    (Δ p permanent z + Δ q permanent z + Δ r permanent z)
    (Δ p (Δ q permanent) z + Δ p (Δ r permanent) z + Δ q (Δ r permanent) z)
    (Δ p (Δ q (Δ r permanent)) z) (S.G z (E p + E q + E r)) (S.C3 z (E p + E q + E r)) g2 g3
    (fun x => by
      rw [← hl x, smul_add, smul_add, ← add_assoc, ← add_assoc,
        affEntry_permanent.three p q r z x x x]; ring)
  exact h3

theorem finrank_M5 : finrank F (M5 F) = 25 := by
  simp [Module.finrank_matrix]

/-- **Lemma 3**: `h ≥ 25 - dim K + rank`, with the rank certified by a nonzero minor of the
Hessian. -/
theorem rank_bound (h2 : (2 : F) ≠ 0) {z : M5 F} (hz : z ∈ S.K) {κ : Type} [Fintype κ]
    [DecidableEq κ] (Pc Qc : κ → Cell)
    (hdet : (Matrix.of fun i j => Δ (Pc i) (Δ (Qc j) permanent) z).det ≠ 0) :
    25 + Fintype.card κ ≤ Fintype.card ι + finrank F S.K := by
  have key := krylov_bound S.b S.c S.D S.h0 S.h1 S.h2 h2 (S.hb hz) (S.hc hz)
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

theorem dim_bound (h2 : (2 : F) ≠ 0) : 25 ≤ Fintype.card ι + finrank F S.K := by
  have key := krylov_bound S.b S.c S.D S.h0 S.h1 S.h2 h2 (S.hb (z := 0) (zero_mem _))
    (S.hc (z := 0) (zero_mem _)) (κ := Fin 0) Fin.elim0 Fin.elim0
    (fun a _ => Subsingleton.elim _ _)
  rw [finrank_M5] at key
  simp only [Fintype.card_fin, add_zero] at key
  exact key

/-- **Lemma 4**: in the Lagrangian case all third differences vanish on `K`. -/
theorem lagr (h2 : (2 : F) ≠ 0) (hLag : 25 = Fintype.card ι + finrank F S.K) {z : M5 F}
    (hz : z ∈ S.K) (p q r : Cell) : Δ p (Δ q (Δ r permanent)) z = 0 := by
  rw [third_eq S hz]
  exact lagrangian_cubic S.b S.c S.D S.h0 S.h1 S.h2 h2 (S.hb hz) (S.hc hz)
    (by rw [finrank_M5]; exact hLag) _

/-- A pattern among the pivots with a nonsingular integer Gram matrix forces a rank bound. -/
theorem pattern_rank (h2 : (2 : F) ≠ 0) {κ : Type} [Fintype κ] [DecidableEq κ]
    (P : Cell → Prop) [DecidablePred P] (ρ γ : Equiv.Perm (Fin 5))
    (hemb : ∀ p, P p → (ρ p.1, γ p.2) ∈ pivots S.K) (Pc Qc : κ → Cell) (Gz : κ → κ → ℤ)
    (hG : ∀ i j, Δ (Pc i) (Δ (Qc j) permanent) (Ind ℤ P) = Gz i j)
    (hdet : (Matrix.of fun i j => ((Gz i j : ℤ) : F)).det ≠ 0) :
    25 + Fintype.card κ ≤ Fintype.card ι + finrank F S.K := by
  let π : Cell → Cell := fun p => (ρ p.1, γ p.2)
  let f : M5 F → F := fun z =>
    (Matrix.of fun i j => Δ (π (Pc i)) (Δ (π (Qc j)) permanent) z).det
  have hpoly : f ∈ polyAlg F :=
    det_mem _ (fun i j => ((good_permanent.diff _).diff _).poly)
  have hhom : Hom (∑ i, wt (π (Pc i)) + ∑ j, wt (π (Qc j))) (60 * Fintype.card κ) f :=
    det_hom _ _ _ (fun i j => by
      have h := (((good_permanent (R := F)).diff (π (Qc j))).diff (π (Pc i))).hom
      rw [show 0 + wt (π (Qc j)) + wt (π (Pc i)) = wt (π (Pc i)) + wt (π (Qc j)) by omega] at h
      exact h)
  obtain ⟨c, hc⟩ := z0_span (F := F) ρ γ P (pivots S.K) hemb
  have hf0 : f (z0 ρ γ P) ≠ 0 := by
    have hmat : (Matrix.of fun i j => Δ (π (Pc i)) (Δ (π (Qc j)) permanent) (z0 ρ γ P : M5 F))
        = Matrix.of fun i j => ((Gz i j : ℤ) : F) := by
      ext i j
      exact witnessG ρ γ P Pc Qc Gz hG i j
    show (Matrix.of fun i j => Δ (π (Pc i)) (Δ (π (Qc j)) permanent) (z0 ρ γ P : M5 F)).det ≠ 0
    rw [hmat]
    exact hdet
  have hex : ∃ z ∈ S.K, f z ≠ 0 := by
    by_contra hall
    push Not at hall
    have := torus S.K hpoly hhom hall c
    rw [← hc] at this
    exact hf0 this
  obtain ⟨z, hz, hfz⟩ := hex
  exact rank_bound S h2 hz _ _ hfz

include S in
/-- The Schur data of a regular representation of `perm₅` has `h ≥ 16`. -/
theorem card_ge_16 (h2 : (2 : F) ≠ 0) : 16 ≤ Fintype.card ι := by
  by_contra hlt
  have hh : Fintype.card ι ≤ 15 := by omega
  have hdim := dim_bound S h2
  have hds := finrank_le_card_pivots S.K
  have T1 : ∀ (p : Cell) (c : Cell → F),
      Δ p permanent (∑ q ∈ pivots S.K, c q • (E q : M5 F)) = 0 := fun p c =>
    torus S.K ((good_permanent (R := F)).diff p).poly ((good_permanent (R := F)).diff p).hom
      (fun z hz => (grad_zero S hz p).1) c
  by_cases h14 : 14 ≤ (pivots S.K).card
  · rcases emb4 _ h14 with ⟨ρ, γ, hemb⟩ | ⟨h15, ⟨ρ, γ, hemb⟩ | ⟨ρ, γ, hemb⟩⟩
    · obtain ⟨c, hc⟩ := z0_span (F := F) ρ γ P4 _ hemb
      have h := T1 (ρ 4, γ 4) c
      rw [← hc, witness4] at h
      exact one_ne_zero h
    · have := pattern_rank S h2 PR ρ γ hemb PcR QcR g6 wR (det_g6 h2)
      simp only [Fintype.card_sum, Fintype.card_fin] at this
      omega
    · have := pattern_rank S h2 PC ρ γ hemb PcC QcC g6 wC (det_g6 h2)
      simp only [Fintype.card_sum, Fintype.card_fin] at this
      omega
  · by_cases h11 : 11 ≤ (pivots S.K).card
    · obtain ⟨ρ, γ, hemb⟩ := emb3 _ h11
      have := pattern_rank S h2 P3 ρ γ hemb Pc4 Qc4 g4 w3 det_g4
      simp only [Fintype.card_fin] at this
      omega
    · have hLag : 25 = Fintype.card ι + finrank F S.K := by omega
      obtain ⟨ρ, γ, hemb⟩ := emb2 (pivots S.K) (by omega)
      have hgood := (((good_permanent (R := F)).diff (ρ 4, γ 4)).diff (ρ 3, γ 3)).diff (ρ 2, γ 2)
      obtain ⟨c, hc⟩ := z0_span (F := F) ρ γ P2 _ hemb
      have h := torus S.K hgood.poly hgood.hom (fun z hz => lagr S h2 hLag hz _ _ _) c
      rw [← hc, witness2] at h
      exact one_ne_zero h

end Schur

/-- **Main theorem.** Let `F` be an infinite field of characteristic `≠ 2`. If
`det (A₀ + A₁(X)) = perm₅(X)` for an affine-linear `m × m` matrix with `rank A₀ = m - 1`
(a *regular* determinantal representation), then `m ≥ 17`. -/
theorem rdc_perm5_ge_17 [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : M5 F →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hdet : ∀ X : M5 F, (A₀ + A₁ X).det = X.permanent) (hreg : A₀.rank + 1 = m) :
    17 ≤ m := by
  obtain ⟨ι, _, _, hcard, ⟨S⟩⟩ := schur_normal_form A₀ A₁ hdet hreg
  have := card_ge_16 S h2
  omega

/-- Scaled version: `det (A₀ + A₁ X) = c · perm₅ X` with `c ≠ 0` (e.g. `c = -1`). -/
theorem rdc_perm5_ge_17_scaled [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : M5 F →ₗ[F] Matrix (Fin m) (Fin m) F)
    (c : F) (hc : c ≠ 0)
    (hdet : ∀ X : M5 F, (A₀ + A₁ X).det = c * X.permanent) (hreg : A₀.rank + 1 = m) :
    17 ≤ m := by
  have hm : 0 < m := by
    by_contra h
    have h0 : m = 0 := by omega
    subst h0
    have := hdet 0
    simp at this
  let i0 : Fin m := ⟨0, hm⟩
  let Dg : Matrix (Fin m) (Fin m) F := diagonal (fun i => if i = i0 then c⁻¹ else 1)
  have hD : Dg.det = c⁻¹ := by simp [Dg, det_diagonal]
  apply rdc_perm5_ge_17 h2 (Dg * A₀) ((LinearMap.mulLeft F Dg).comp A₁)
  · intro X
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← mul_add, det_mul, hD, hdet, inv_mul_cancel_left₀ hc]
  · rw [rank_mul_eq_right_of_isUnit_det _ _ (by rw [hD]; exact (inv_ne_zero hc).isUnit)]
    exact hreg

/-- The main theorem with the linear part given by its 25 coefficient matrices. -/
theorem rdc_perm5_ge_17' [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (B : Fin 5 → Fin 5 → Matrix (Fin m) (Fin m) F)
    (hdet : ∀ X : Matrix (Fin 5) (Fin 5) F,
      (A₀ + ∑ i, ∑ j, X i j • B i j).det = X.permanent)
    (hreg : A₀.rank + 1 = m) : 17 ≤ m := by
  let A₁ : M5 F →ₗ[F] Matrix (Fin m) (Fin m) F :=
    { toFun := fun X => ∑ i, ∑ j, X i j • B i j
      map_add' := fun X Y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun s X => by simp [mul_smul, Finset.smul_sum] }
  exact rdc_perm5_ge_17 h2 A₀ A₁ hdet hreg

/-- The complex case: `rdc_ℂ(perm₅) ≥ 17`. -/
theorem rdc_perm5_complex {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℂ)
    (B : Fin 5 → Fin 5 → Matrix (Fin m) (Fin m) ℂ)
    (hdet : ∀ X : Matrix (Fin 5) (Fin 5) ℂ,
      (A₀ + ∑ i, ∑ j, X i j • B i j).det = X.permanent)
    (hreg : A₀.rank + 1 = m) : 17 ≤ m :=
  rdc_perm5_ge_17' (by norm_num) A₀ B hdet hreg

end Perm5
