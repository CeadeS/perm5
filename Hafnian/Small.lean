/-
The hafnians of order 8, 10 and 12 (degrees 4, 5 and 6): lower bounds from the Hessian
minor of size `6` at a matching and the Erdős–Gallai bound.
-/
import Hafnian.Generic
import PermN.ABP
import PermN.SymmSchur

open Matrix Finset Module Polynomial PermN

noncomputable section

namespace Hafnian

variable {F : Type*} [Field F]

/-! ### The Schur data of a hafnian -/

section Schur

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  (S : SchurDataV (haf n : (Edge (2 * n) → F) → F) n ι)

/-- The coefficients of `lam`, `lam ^ 2`, `lam ^ 3` of `haf (z + lam • y)` at a point `z`
of the endpoint kernel. -/
theorem coefsG [Infinite F] {z : Edge (2 * n) → F} (hbz : S.b z = 0) (hcz : S.c z = 0)
    (y : Edge (2 * n) → F) :
    coefH 1 univ z y = 0 ∧ coefH 2 univ z y = tri (S.b y) (S.D z ^ (n - 2)) (S.c y)
      ∧ coefH 3 univ z y = tri (S.b y) (S1 (S.D z) (S.D y) (n - 2)) (S.c y) := by
  obtain ⟨Rp, hR⟩ := line_expand S.b S.c S.D hbz hcz (n - 2) y
  have := poly_coeffs3 (lineH univ z y) _ _ Rp (fun lam => by
    rw [lineH_eval, ← hR lam]
    exact (S.htop _).symm)
  rwa [lineH_coeff, lineH_coeff, lineH_coeff] at this

theorem hess_unitG [Infinite F] {z : Edge (2 * n) → F} (hbz : S.b z = 0) (hcz : S.c z = 0)
    (e f : Edge (2 * n)) :
    tri (S.b (Gen.E e)) (S.D z ^ (n - 2)) (S.c (Gen.E f))
      + tri (S.b (Gen.E f)) (S.D z ^ (n - 2)) (S.c (Gen.E e))
      = coefH 2 univ z ((Gen.E e : Edge (2 * n) → F) + Gen.E f) := by
  have h0 : ∀ g : Edge (2 * n), coefH 2 univ z (Gen.E g : Edge (2 * n) → F) = 0 := by
    intro g
    have := coefH_two_scaled univ z g g (1 : F) 0
    simpa using this
  have h1 := (coefsG S hbz hcz ((Gen.E e : Edge (2 * n) → F) + Gen.E f)).2.1
  have h2 := (coefsG S hbz hcz (Gen.E e : Edge (2 * n) → F)).2.1
  have h3 := (coefsG S hbz hcz (Gen.E f : Edge (2 * n) → F)).2.1
  rw [h0] at h2 h3
  rw [h1]
  simp only [map_add, tri_add_left, tri_add_right]
  linear_combination h2 + h3

/-- The condition of the Krylov inequalities for the six unit vectors of a Hessian minor. -/
theorem hinjG [Infinite F] {z : Edge (2 * n) → F} (hbz : S.b z = 0) (hcz : S.c z = 0)
    (ed fd : Fin 6 → Edge (2 * n))
    (hdet : (Matrix.of fun i j =>
      coefH 2 univ z ((Gen.E (ed i) : Edge (2 * n) → F) + Gen.E (fd j))).det ≠ 0) :
    ∀ a : Fin 6 → F,
      (∀ j, ∑ i, a i * (tri (S.b (Gen.E (ed i))) (S.D z ^ (n - 2)) (S.c (Gen.E (fd j)))
        + tri (S.b (Gen.E (fd j))) (S.D z ^ (n - 2)) (S.c (Gen.E (ed i)))) = 0) → a = 0 := by
  intro a ha
  apply Matrix.eq_zero_of_vecMul_eq_zero hdet
  funext j
  simp only [vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
  rw [← ha j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hess_unitG S hbz hcz]

end Schur

/-! ### Order 8 (degree 4) -/

theorem card_edge8 : Fintype.card (Edge 8) = 28 := by decide

section Haf8

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  (S : SchurDataV (haf 4 : (Edge 8 → F) → F) 4 ι)

theorem hpol8 [Infinite F] {z : Edge 8 → F} (hbz : S.b z = 0) (hcz : S.c z = 0) :
    ∀ k, k ≤ 1 → ∀ y y' : Edge 8 → F,
      tri (S.b y) (S.D z ^ k) (S.c y') + tri (S.b y') (S.D z ^ k) (S.c y) = 0 := fun k hk y y' =>
  pol_gen S.b S.c S.D hbz hcz (r := 1) (fun k hk y => S.hlow k (by omega) y) k hk y y'

include S in
/-- The dimension bound `B` of the Schur data of the hafnian of order 8 is at least `36`. -/
theorem card8_B [Infinite F] {B : ℕ} (hB : Budget4 S.b S.c S.D B) : 36 ≤ B := by
  by_contra hlt
  set K : Submodule F (Edge 8 → F) := LinearMap.ker S.b ⊓ LinearMap.ker S.c with hK
  have hKb : ∀ z ∈ K, S.b z = 0 := fun z hz => LinearMap.mem_ker.mp hz.1
  have hKc : ∀ z ∈ K, S.c z = 0 := fun z hz => LinearMap.mem_ker.mp hz.2
  have hV : finrank F (Edge 8 → F) = 28 := by
    rw [Module.finrank_fintype_fun_eq_card, card_edge8]
  have hdim : 2 * finrank F (Edge 8 → F) + Fintype.card (Fin 0) ≤ B + 2 * finrank F K :=
    krylov_bound_4_B S.b S.c S.D (hpol8 S (z := 0) (map_zero _) (map_zero _)) (κ := Fin 0)
      Fin.elim0 Fin.elim0 (hB.lin 0 (map_zero _) (map_zero _) (Fin 0) Fin.elim0)
      (fun a _ => Subsingleton.elim _ _)
  rw [hV] at hdim
  simp only [Fintype.card_fin, add_zero] at hdim
  have hds := Gen.finrank_le_card_pivots wS K
  have hK1 : ∀ z ∈ K, ∀ y, coefH 1 univ z y = 0 := fun z hz y =>
    (coefsG S (hKb z hz) (hKc z hz) y).1
  have hno := gen_no_matching K hK1 3 (by norm_num)
  have h13 := eg_bound _ 2 (by norm_num) hno 13 (by decide)
  by_cases h2m : HasMatching (Gen.pivots wS K) 2
  · obtain ⟨ed, fd, z, hz, hdet⟩ := gen_minor6 K 2 (by norm_num) h2m
    have key : 2 * finrank F (Edge 8 → F) + Fintype.card (Fin 6) ≤ B + 2 * finrank F K :=
      krylov_bound_4_B S.b S.c S.D (hpol8 S (hKb z hz) (hKc z hz))
      (fun i => (Gen.E (ed i) : Edge 8 → F)) (fun j => (Gen.E (fd j) : Edge 8 → F))
      (hB.lin z (hKb z hz) (hKc z hz) (Fin 6) _) (hinjG S (hKb z hz) (hKc z hz) ed fd hdet)
    rw [hV, Fintype.card_fin] at key
    omega
  · have h7 := eg_bound _ 1 (by norm_num) h2m 7 (by decide)
    omega

end Haf8

/-- **The hafnian of order 8.** Let `F` be an infinite field with `2 ≠ 0`. If
`det (A₀ + A₁ X) = haf X` with `rank A₀ = m - 1`, then `m ≥ 19`. -/
theorem rdc_haf8_ge_19 [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : (Edge 8 → F) →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hdet : ∀ X, (A₀ + A₁ X).det = haf 4 X) (hreg : A₀.rank + 1 = m) : 19 ≤ m := by
  obtain ⟨ι, _, _, hcard, ⟨S⟩⟩ :=
    schur_normal_form_hom (V := Edge 8 → F) (d := 4) (by norm_num)
      (haf 4 : (Edge 8 → F) → F) (haf_smul 4) A₀ A₁ hdet hreg
  have := card8_B S (budget4_ord S.b S.c S.D (fun z hbz hcz => hpol8 S hbz hcz))
  omega

/-- The same for `det (A₀ + A₁ X) = c * haf X` with `c ≠ 0`. -/
theorem rdc_haf8_ge_19_scaled [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : (Edge 8 → F) →ₗ[F] Matrix (Fin m) (Fin m) F)
    (c : F) (hc : c ≠ 0)
    (hdet : ∀ X, (A₀ + A₁ X).det = c * haf 4 X) (hreg : A₀.rank + 1 = m) : 19 ≤ m := by
  have hm : 0 < m := by omega
  let i0 : Fin m := ⟨0, hm⟩
  let Dg : Matrix (Fin m) (Fin m) F := diagonal (fun i => if i = i0 then c⁻¹ else 1)
  have hD : Dg.det = c⁻¹ := by simp [Dg, det_diagonal]
  apply rdc_haf8_ge_19 h2 (Dg * A₀) ((LinearMap.mulLeft F Dg).comp A₁)
  · intro X
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← mul_add, det_mul, hD, hdet, inv_mul_cancel_left₀ hc]
  · rw [rank_mul_eq_right_of_isUnit_det _ _ (by rw [hD]; exact (inv_ne_zero hc).isUnit)]
    exact hreg

/-- **Branching programs.** Every algebraic branching program that computes the hafnian of
order 8 has at least `20` vertices. -/
theorem abp_haf8_ge_20 [Infinite F] (h2 : (2 : F) ≠ 0) {s : ℕ} (hs : 2 ≤ s)
    (P : ABP (Edge 8 → F) F s) (heval : ∀ X, P.eval hs X = haf 4 X) : 20 ≤ s := by
  have h0 : haf 4 (0 : Edge 8 → F) = 0 := by
    have := haf_smul 4 (0 : F) (0 : Edge 8 → F)
    simpa using this
  obtain ⟨m, A₀, A₁, rfl, hdet, hreg⟩ := P.exists_regular_det hs (by rw [heval, h0])
  have := rdc_haf8_ge_19_scaled h2 A₀ A₁ ((-1) ^ m) (pow_ne_zero m (by simp))
    (fun X => by rw [hdet, heval]) hreg
  omega

/-- **Symmetric representations.** A regular determinantal representation of the hafnian of
order 8 by symmetric matrices has size at least `37`. -/
theorem rsdc_haf8_ge_37 [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : (Edge 8 → F) →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ X, (A₁ X)ᵀ = A₁ X)
    (hdet : ∀ X, (A₀ + A₁ X).det = haf 4 X) (hreg : A₀.rank + 1 = m) : 37 ≤ m := by
  obtain ⟨ι, _, _, hcard, S, M, hM, hinj, hcM, hDM⟩ :=
    symm_schur_normal_form (V := Edge 8 → F) (d := 4) h2 (by norm_num)
      (haf 4 : (Edge 8 → F) → F) (haf_smul 4) A₀ A₁ hsym₀ hsym₁ hdet hreg
  have := card8_B S (budget4_sym S.b S.c S.D M hcM hDM h2 hM hinj (fun z hbz hcz => hpol8 S hbz hcz))
  omega

/-! ### Order 10 (degree 5) -/

theorem card_edge10 : Fintype.card (Edge 10) = 45 := by decide

section Haf10

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  (S : SchurDataV (haf 5 : (Edge 10 → F) → F) 5 ι)

theorem hpol10 [Infinite F] {z : Edge 10 → F} (hbz : S.b z = 0) (hcz : S.c z = 0) :
    ∀ k, k ≤ 2 → ∀ y y' : Edge 10 → F,
      tri (S.b y) (S.D z ^ k) (S.c y') + tri (S.b y') (S.D z ^ k) (S.c y) = 0 := fun k hk y y' =>
  pol_gen S.b S.c S.D hbz hcz (r := 2) (fun k hk y => S.hlow k (by omega) y) k hk y y'

include S in
/-- The dimension bound `N` of the Schur data of the hafnian of order 10 is at least `27`. -/
theorem card10_B [Infinite F] (h2 : (2 : F) ≠ 0) {N : ℕ} (hN : Budget5 S.b S.c S.D N) :
    27 ≤ N := by
  by_contra hlt
  set K : Submodule F (Edge 10 → F) := LinearMap.ker S.b ⊓ LinearMap.ker S.c with hK
  have hKb : ∀ z ∈ K, S.b z = 0 := fun z hz => LinearMap.mem_ker.mp hz.1
  have hKc : ∀ z ∈ K, S.c z = 0 := fun z hz => LinearMap.mem_ker.mp hz.2
  have hQ2 : ∀ y, tri (S.b y) (S.D y ^ 2) (S.c y) = 0 := fun y => S.hlow 2 (by norm_num) y
  have hV : finrank F (Edge 10 → F) = 45 := by
    rw [Module.finrank_fintype_fun_eq_card, card_edge10]
  have hdim : finrank F (Edge 10 → F) + Fintype.card (Fin 0) ≤ N + finrank F K :=
    krylov_bound_B S.b S.c S.D hQ2 h2 (z := 0) (map_zero _) (map_zero _) (κ := Fin 0)
      Fin.elim0 Fin.elim0 (hN.lin 0 (map_zero _) (map_zero _) (Fin 0) Fin.elim0)
      (fun a _ => Subsingleton.elim _ _)
  rw [hV] at hdim
  simp only [Fintype.card_fin, add_zero] at hdim
  have hds := Gen.finrank_le_card_pivots wS K
  have hK1 : ∀ z ∈ K, ∀ y, coefH 1 univ z y = 0 := fun z hz y =>
    (coefsG S (hKb z hz) (hKc z hz) y).1
  have hno := gen_no_matching K hK1 4 (by norm_num)
  have h24 := eg_bound _ 3 (by norm_num) hno 24 (by decide)
  by_cases h3m : HasMatching (Gen.pivots wS K) 3
  · obtain ⟨ed, fd, z, hz, hdet⟩ := gen_minor6 K 3 (by norm_num) h3m
    have key : finrank F (Edge 10 → F) + Fintype.card (Fin 6) ≤ N + finrank F K :=
      krylov_bound_B S.b S.c S.D hQ2 h2 (hKb z hz) (hKc z hz)
      (fun i => (Gen.E (ed i) : Edge 10 → F)) (fun j => (Gen.E (fd j) : Edge 10 → F))
      (hN.lin z (hKb z hz) (hKc z hz) (Fin 6) _) (hinjG S (hKb z hz) (hKc z hz) ed fd hdet)
    rw [hV, Fintype.card_fin] at key
    omega
  · have h17 := eg_bound _ 2 (by norm_num) h3m 17 (by decide)
    omega

end Haf10

/-- **The hafnian of order 10.** Let `F` be an infinite field with `2 ≠ 0`. If
`det (A₀ + A₁ X) = haf X` with `rank A₀ = m - 1`, then `m ≥ 28`. -/
theorem rdc_haf10_ge_28 [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : (Edge 10 → F) →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hdet : ∀ X, (A₀ + A₁ X).det = haf 5 X) (hreg : A₀.rank + 1 = m) : 28 ≤ m := by
  obtain ⟨ι, _, _, hcard, ⟨S⟩⟩ :=
    schur_normal_form_hom (V := Edge 10 → F) (d := 5) (by norm_num)
      (haf 5 : (Edge 10 → F) → F) (haf_smul 5) A₀ A₁ hdet hreg
  have := card10_B S h2 (budget5_ord S.b S.c S.D (fun z hbz hcz => hpol10 S hbz hcz))
  omega

/-- The same for `det (A₀ + A₁ X) = c * haf X` with `c ≠ 0`. -/
theorem rdc_haf10_ge_28_scaled [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : (Edge 10 → F) →ₗ[F] Matrix (Fin m) (Fin m) F)
    (c : F) (hc : c ≠ 0)
    (hdet : ∀ X, (A₀ + A₁ X).det = c * haf 5 X) (hreg : A₀.rank + 1 = m) : 28 ≤ m := by
  have hm : 0 < m := by omega
  let i0 : Fin m := ⟨0, hm⟩
  let Dg : Matrix (Fin m) (Fin m) F := diagonal (fun i => if i = i0 then c⁻¹ else 1)
  have hD : Dg.det = c⁻¹ := by simp [Dg, det_diagonal]
  apply rdc_haf10_ge_28 h2 (Dg * A₀) ((LinearMap.mulLeft F Dg).comp A₁)
  · intro X
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← mul_add, det_mul, hD, hdet, inv_mul_cancel_left₀ hc]
  · rw [rank_mul_eq_right_of_isUnit_det _ _ (by rw [hD]; exact (inv_ne_zero hc).isUnit)]
    exact hreg

/-- **Branching programs.** Every algebraic branching program that computes the hafnian of
order 10 has at least `29` vertices. -/
theorem abp_haf10_ge_29 [Infinite F] (h2 : (2 : F) ≠ 0) {s : ℕ} (hs : 2 ≤ s)
    (P : ABP (Edge 10 → F) F s) (heval : ∀ X, P.eval hs X = haf 5 X) : 29 ≤ s := by
  have h0 : haf 5 (0 : Edge 10 → F) = 0 := by
    have := haf_smul 5 (0 : F) (0 : Edge 10 → F)
    simpa using this
  obtain ⟨m, A₀, A₁, rfl, hdet, hreg⟩ := P.exists_regular_det hs (by rw [heval, h0])
  have := rdc_haf10_ge_28_scaled h2 A₀ A₁ ((-1) ^ m) (pow_ne_zero m (by simp))
    (fun X => by rw [hdet, heval]) hreg
  omega

/-- **Symmetric representations.** A regular determinantal representation of the hafnian of
order 10 by symmetric matrices has size at least `55`. -/
theorem rsdc_haf10_ge_55 [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : (Edge 10 → F) →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ X, (A₁ X)ᵀ = A₁ X)
    (hdet : ∀ X, (A₀ + A₁ X).det = haf 5 X) (hreg : A₀.rank + 1 = m) : 55 ≤ m := by
  obtain ⟨ι, _, _, hcard, S, M, hM, hinj, hcM, hDM⟩ :=
    symm_schur_normal_form (V := Edge 10 → F) (d := 5) h2 (by norm_num)
      (haf 5 : (Edge 10 → F) → F) (haf_smul 5) A₀ A₁ hsym₀ hsym₁ hdet hreg
  have := card10_B S h2 (budget5_sym S.b S.c S.D M hcM hDM h2 hM hinj (fun z hbz hcz => hpol10 S hbz hcz))
  omega

/-! ### Order 12 (degree 6) -/

theorem card_edge12 : Fintype.card (Edge 12) = 66 := by decide

section Haf12

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  (S : SchurDataV (haf 6 : (Edge 12 → F) → F) 6 ι)

theorem hpol12 [Infinite F] {z : Edge 12 → F} (hbz : S.b z = 0) (hcz : S.c z = 0) :
    ∀ k, k ≤ 3 → ∀ y y' : Edge 12 → F,
      tri (S.b y) (S.D z ^ k) (S.c y') + tri (S.b y') (S.D z ^ k) (S.c y) = 0 := fun k hk y y' =>
  pol_gen S.b S.c S.D hbz hcz (r := 3) (fun k hk y => S.hlow k (by omega) y) k hk y y'

include S in
/-- The dimension bound `B` of the Schur data of the hafnian of order 12 is at least `74`. -/
theorem card12_B [Infinite F] (h2 : (2 : F) ≠ 0) {B : ℕ} (hB : Budget6 S.b S.c S.D B) :
    74 ≤ B := by
  by_contra hlt
  set K : Submodule F (Edge 12 → F) := LinearMap.ker S.b ⊓ LinearMap.ker S.c with hK
  have hKb : ∀ z ∈ K, S.b z = 0 := fun z hz => LinearMap.mem_ker.mp hz.1
  have hKc : ∀ z ∈ K, S.c z = 0 := fun z hz => LinearMap.mem_ker.mp hz.2
  have hV : finrank F (Edge 12 → F) = 66 := by
    rw [Module.finrank_fintype_fun_eq_card, card_edge12]
  have hdim : 2 * finrank F (Edge 12 → F) + 3 * Fintype.card (Fin 0)
      ≤ B + 2 * finrank F K :=
    krylov_bound_6_B S.b S.c S.D (hpol12 S (z := 0) (map_zero _) (map_zero _)) (κ := Fin 0)
      Fin.elim0 Fin.elim0 (hB.lin 0 (map_zero _) (map_zero _) (Fin 0) Fin.elim0)
      (fun a _ => Subsingleton.elim _ _)
  rw [hV] at hdim
  simp only [Fintype.card_fin, mul_zero, add_zero] at hdim
  have hds := Gen.finrank_le_card_pivots wS K
  have hK1 : ∀ z ∈ K, ∀ y, coefH 1 univ z y = 0 := fun z hz y =>
    (coefsG S (hKb z hz) (hKc z hz) y).1
  have hno := gen_no_matching K hK1 5 (by norm_num)
  have h38 := eg_bound _ 4 (by norm_num) hno 38 (by decide)
  by_cases h4m : HasMatching (Gen.pivots wS K) 4
  · obtain ⟨ed, fd, z, hz, hdet⟩ := gen_minor6 K 4 (by norm_num) h4m
    have key : 2 * finrank F (Edge 12 → F) + 3 * Fintype.card (Fin 6)
        ≤ B + 2 * finrank F K :=
      krylov_bound_6_B S.b S.c S.D (hpol12 S (hKb z hz) (hKc z hz))
      (fun i => (Gen.E (ed i) : Edge 12 → F)) (fun j => (Gen.E (fd j) : Edge 12 → F))
      (hB.lin z (hKb z hz) (hKc z hz) (Fin 6) _) (hinjG S (hKb z hz) (hKc z hz) ed fd hdet)
    rw [hV, Fintype.card_fin] at key
    omega
  · have h30 := eg_bound _ 3 (by norm_num) h4m 30 (by decide)
    by_cases h3m : HasMatching (Gen.pivots wS K) 3
    · obtain ⟨q, L, hrank, hker⟩ := exists_codim_map_B S.b S.c S.D (N := B / 2)
        (fun z hbz hcz => by have := hB.id z hbz hcz; omega)
      refine gen_cubic K 3 (by norm_num) L (fun z hz => ?_) (fun z hz y hzy => ?_) h3m
      · have h1 : finrank F (LinearMap.range (L z)) + finrank F (Edge 12 → F)
            ≤ B / 2 + finrank F K := hrank z (hKb z hz) (hKc z hz)
        rw [hV] at h1
        omega
      · obtain ⟨w, hbw, hcw⟩ := hker z y hzy
        rw [(coefsG S (hKb z hz) (hKc z hz) y).2.2]
        exact pointwise_cubic_gen S.b S.c S.D (hKb z hz) (hKc z hz) (r := 3)
          (fun k hk y => S.hlow k (by omega) y) 1 rfl h2 hbw hcw
    · have h21 := eg_bound _ 2 (by norm_num) h3m 21 (by decide)
      omega

end Haf12

/-- **The hafnian of order 12.** Let `F` be an infinite field with `2 ≠ 0`. If
`det (A₀ + A₁ X) = haf X` with `rank A₀ = m - 1`, then `m ≥ 38`. -/
theorem rdc_haf12_ge_38 [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : (Edge 12 → F) →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hdet : ∀ X, (A₀ + A₁ X).det = haf 6 X) (hreg : A₀.rank + 1 = m) : 38 ≤ m := by
  obtain ⟨ι, _, _, hcard, ⟨S⟩⟩ :=
    schur_normal_form_hom (V := Edge 12 → F) (d := 6) (by norm_num)
      (haf 6 : (Edge 12 → F) → F) (haf_smul 6) A₀ A₁ hdet hreg
  have := card12_B S h2 (budget6_ord S.b S.c S.D (fun z hbz hcz => hpol12 S hbz hcz))
  omega

/-- The same for `det (A₀ + A₁ X) = c * haf X` with `c ≠ 0`. -/
theorem rdc_haf12_ge_38_scaled [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : (Edge 12 → F) →ₗ[F] Matrix (Fin m) (Fin m) F)
    (c : F) (hc : c ≠ 0)
    (hdet : ∀ X, (A₀ + A₁ X).det = c * haf 6 X) (hreg : A₀.rank + 1 = m) : 38 ≤ m := by
  have hm : 0 < m := by omega
  let i0 : Fin m := ⟨0, hm⟩
  let Dg : Matrix (Fin m) (Fin m) F := diagonal (fun i => if i = i0 then c⁻¹ else 1)
  have hD : Dg.det = c⁻¹ := by simp [Dg, det_diagonal]
  apply rdc_haf12_ge_38 h2 (Dg * A₀) ((LinearMap.mulLeft F Dg).comp A₁)
  · intro X
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← mul_add, det_mul, hD, hdet, inv_mul_cancel_left₀ hc]
  · rw [rank_mul_eq_right_of_isUnit_det _ _ (by rw [hD]; exact (inv_ne_zero hc).isUnit)]
    exact hreg

/-- **Branching programs.** Every algebraic branching program that computes the hafnian of
order 12 has at least `39` vertices. -/
theorem abp_haf12_ge_39 [Infinite F] (h2 : (2 : F) ≠ 0) {s : ℕ} (hs : 2 ≤ s)
    (P : ABP (Edge 12 → F) F s) (heval : ∀ X, P.eval hs X = haf 6 X) : 39 ≤ s := by
  have h0 : haf 6 (0 : Edge 12 → F) = 0 := by
    have := haf_smul 6 (0 : F) (0 : Edge 12 → F)
    simpa using this
  obtain ⟨m, A₀, A₁, rfl, hdet, hreg⟩ := P.exists_regular_det hs (by rw [heval, h0])
  have := rdc_haf12_ge_38_scaled h2 A₀ A₁ ((-1) ^ m) (pow_ne_zero m (by simp))
    (fun X => by rw [hdet, heval]) hreg
  omega

/-- **Symmetric representations.** A regular determinantal representation of the hafnian of
order 12 by symmetric matrices has size at least `75`. -/
theorem rsdc_haf12_ge_75 [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : (Edge 12 → F) →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ X, (A₁ X)ᵀ = A₁ X)
    (hdet : ∀ X, (A₀ + A₁ X).det = haf 6 X) (hreg : A₀.rank + 1 = m) : 75 ≤ m := by
  obtain ⟨ι, _, _, hcard, S, M, hM, hinj, hcM, hDM⟩ :=
    symm_schur_normal_form (V := Edge 12 → F) (d := 6) h2 (by norm_num)
      (haf 6 : (Edge 12 → F) → F) (haf_smul 6) A₀ A₁ hsym₀ hsym₁ hdet hreg
  have := card12_B S h2 (budget6_sym S.b S.c S.D M hcM hDM h2 hM hinj (fun z hbz hcz => hpol12 S hbz hcz))
  omega

end Hafnian
