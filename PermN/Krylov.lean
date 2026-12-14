/-
Lemma 3 (endpoint-kernel Krylov inequality) and Lemma 4 (Lagrangian cubic lemma),
in abstract form for linear maps `b, c : V → F^ι`, `D : V → M_ι(F)`.
-/
import PermN.Basic

open Matrix Module

set_option linter.unusedSectionVars false

namespace PermN

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The trilinear pairing `β · M · γ`. -/
def tri (β : ι → F) (M : Matrix ι ι F) (γ : ι → F) : F := β ⬝ᵥ (M *ᵥ γ)

section tri

variable (β β' : ι → F) (M N : Matrix ι ι F) (γ γ' : ι → F) (s : F)

theorem tri_add_left : tri (β + β') M γ = tri β M γ + tri β' M γ := by simp [tri, add_dotProduct]
theorem tri_add_mid : tri β (M + N) γ = tri β M γ + tri β N γ := by
  simp [tri, add_mulVec, dotProduct_add]
theorem tri_add_right : tri β M (γ + γ') = tri β M γ + tri β M γ' := by
  simp [tri, mulVec_add, dotProduct_add]
theorem tri_neg_left : tri (-β) M γ = -tri β M γ := by simp [tri]
theorem tri_neg_mid : tri β (-M) γ = -tri β M γ := by simp [tri, neg_mulVec]
theorem tri_neg_right : tri β M (-γ) = -tri β M γ := by simp [tri, mulVec_neg]
theorem tri_smul_left : tri (s • β) M γ = s * tri β M γ := by simp [tri]
theorem tri_smul_mid : tri β (s • M) γ = s * tri β M γ := by
  simp [tri, smul_mulVec, dotProduct_smul]
theorem tri_smul_right : tri β M (s • γ) = s * tri β M γ := by
  simp [tri, mulVec_smul, dotProduct_smul]
theorem tri_zero_left : tri (0 : ι → F) M γ = 0 := by simp [tri]
theorem tri_zero_right : tri β M (0 : ι → F) = 0 := by simp [tri]
theorem tri_vecMul_left : tri (β ᵥ* N) M γ = tri β (N * M) γ := by
  simp only [tri]
  rw [← dotProduct_mulVec, mulVec_mulVec]
theorem tri_mulVec_right : tri β M (N *ᵥ γ) = tri β (M * N) γ := by
  simp only [tri]
  rw [mulVec_mulVec]

theorem tri_sum_left {κ : Type*} (t : Finset κ) (a : κ → F) (βs : κ → ι → F) :
    tri (∑ i ∈ t, a i • βs i) M γ = ∑ i ∈ t, a i * tri (βs i) M γ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [tri_zero_left]
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, tri_add_left,
      tri_smul_left, ih]

theorem tri_sum_right {κ : Type*} (t : Finset κ) (a : κ → F) (γs : κ → ι → F) :
    tri β M (∑ i ∈ t, a i • γs i) = ∑ i ∈ t, a i * tri β M (γs i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [tri_zero_right]
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, tri_add_right,
      tri_smul_right, ih]

end tri

/-- A subspace of the hyperbolic space `F^ι × F^ι` that is totally isotropic has
dimension at most `|ι|`. -/
theorem finrank_le_of_isotropic (Wsub : Submodule F ((ι → F) × (ι → F)))
    (h : ∀ u ∈ Wsub, ∀ v ∈ Wsub, u.1 ⬝ᵥ v.2 + v.1 ⬝ᵥ u.2 = 0) :
    finrank F Wsub ≤ Fintype.card ι := by
  let J : ((ι → F) × (ι → F)) →ₗ[F] Module.Dual F ((ι → F) × (ι → F)) :=
    LinearMap.mk₂ F (fun u v => u.1 ⬝ᵥ v.2 + v.1 ⬝ᵥ u.2)
      (by intro u u' v; simp [add_dotProduct, dotProduct_add]; ring)
      (by intro s u v; simp [smul_dotProduct, dotProduct_smul]; ring)
      (by intro u v v'; simp [add_dotProduct, dotProduct_add]; ring)
      (by intro s u v; simp [smul_dotProduct, dotProduct_smul]; ring)
  have hJ : Function.Injective J := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · have := LinearMap.congr_fun hu (0, Pi.single i 1)
      simpa [J] using this
    · have := LinearMap.congr_fun hu (Pi.single i 1, 0)
      simpa [J] using this
  have hmap : Wsub.map J ≤ Wsub.dualAnnihilator := by
    rintro φ ⟨u, hu, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro v hv
    exact h u hu v hv
  have h1 : finrank F (Wsub.map J) = finrank F Wsub :=
    (Submodule.equivMapOfInjective J hJ Wsub).finrank_eq.symm
  have h3 := Subspace.finrank_add_finrank_dualAnnihilator_eq Wsub
  have h4 := Submodule.finrank_mono hmap
  have h5 : finrank F ((ι → F) × (ι → F)) = Fintype.card ι + Fintype.card ι := by
    simp [Module.finrank_prod]
  omega

variable {V : Type*} [AddCommGroup V] [Module F V]
variable (b c : V →ₗ[F] (ι → F)) (D : V →ₗ[F] Matrix ι ι F)

section polar

variable (hQ0 : ∀ y, b y ⬝ᵥ c y = 0) (hQ1 : ∀ y, tri (b y) (D y) (c y) = 0)
  (hQ2 : ∀ y, tri (b y) (D y ^ 2) (c y) = 0)
  {z : V} (hbz : b z = 0) (hcz : c z = 0)

include hQ0 in
theorem pol0 (y y' : V) : b y ⬝ᵥ c y' + b y' ⬝ᵥ c y = 0 := by
  have h := hQ0 (y + y')
  have h1 := hQ0 y
  have h2 := hQ0 y'
  simp only [map_add, add_dotProduct, dotProduct_add] at h
  linear_combination h - h1 - h2

include hQ1 hbz hcz in
theorem q1 (y : V) : tri (b y) (D z) (c y) = 0 := by
  have h := hQ1 (z + y)
  have h1 := hQ1 y
  simp only [map_add, hbz, hcz, zero_add, tri_add_mid] at h
  linear_combination h - h1

include hQ1 hbz hcz in
theorem pol1 (y y' : V) : tri (b y) (D z) (c y') + tri (b y') (D z) (c y) = 0 := by
  have h := q1 b c D hQ1 hbz hcz (y + y')
  have h1 := q1 b c D hQ1 hbz hcz y
  have h2 := q1 b c D hQ1 hbz hcz y'
  simp only [map_add, tri_add_left, tri_add_right] at h
  linear_combination h - h1 - h2

include hQ2 hbz hcz in
theorem q2 (h2 : (2 : F) ≠ 0) (y : V) : tri (b y) (D z ^ 2) (c y) = 0 := by
  have hp := hQ2 (z + y)
  have hm := hQ2 (z + -y)
  have h0 := hQ2 y
  simp only [map_add, map_neg, hbz, hcz, zero_add, pow_two, add_mul, mul_add, neg_mul, mul_neg,
    neg_neg, tri_add_mid, tri_neg_left, tri_neg_mid, tri_neg_right] at hp hm h0
  have : (2 : F) * tri (b y) (D z * D z) (c y) = 0 := by
    linear_combination hp + hm - 2 * h0
  rw [pow_two]
  exact (mul_eq_zero.mp this).resolve_left h2

include hQ2 hbz hcz in
theorem pol2 (h2 : (2 : F) ≠ 0) (y y' : V) :
    tri (b y) (D z ^ 2) (c y') + tri (b y') (D z ^ 2) (c y) = 0 := by
  have h := q2 b c D hQ2 hbz hcz h2 (y + y')
  have h1 := q2 b c D hQ2 hbz hcz h2 y
  have h2 := q2 b c D hQ2 hbz hcz h2 y'
  simp only [map_add, tri_add_left, tri_add_right] at h
  linear_combination h - h1 - h2

end polar

/-- `Φ(y) = (b y, c y)`. -/
def Φ : V →ₗ[F] (ι → F) × (ι → F) := b.prod c

/-- The operator `𝒟_z (β, γ) = (β D(z), D(z) γ)`. -/
def Dop (z : V) : ((ι → F) × (ι → F)) →ₗ[F] (ι → F) × (ι → F) where
  toFun u := (u.1 ᵥ* D z, D z *ᵥ u.2)
  map_add' u v := by simp [add_vecMul, mulVec_add]
  map_smul' s u := by simp [smul_vecMul, mulVec_smul]

/-- `Ψ(y, x) = Φ y + 𝒟_z Φ (L x)`. -/
def Ψ {X : Type*} [AddCommGroup X] [Module F X] (z : V) (L : X →ₗ[F] V) :
    (V × X) →ₗ[F] (ι → F) × (ι → F) :=
  (Φ b c).comp (LinearMap.fst F V X) +
    ((Dop D z).comp ((Φ b c).comp (L.comp (LinearMap.snd F V X))))

theorem Ψ_apply {X : Type*} [AddCommGroup X] [Module F X] (z : V) (L : X →ₗ[F] V) (y : V)
    (x : X) : Ψ b c D z L (y, x) = (b y + b (L x) ᵥ* D z, c y + D z *ᵥ c (L x)) := by
  simp [Ψ, Φ, Dop]

section main

variable (hQ0 : ∀ y, b y ⬝ᵥ c y = 0) (hQ1 : ∀ y, tri (b y) (D y) (c y) = 0)
  (hQ2 : ∀ y, tri (b y) (D y ^ 2) (c y) = 0) (h2 : (2 : F) ≠ 0)
  {z : V} (hbz : b z = 0) (hcz : c z = 0)

include hQ0 hQ1 hQ2 h2 hbz hcz in
theorem range_isotropic {X : Type*} [AddCommGroup X] [Module F X] (L : X →ₗ[F] V) :
    ∀ u ∈ LinearMap.range (Ψ b c D z L), ∀ v ∈ LinearMap.range (Ψ b c D z L),
      u.1 ⬝ᵥ v.2 + v.1 ⬝ᵥ u.2 = 0 := by
  rintro _ ⟨⟨y, x⟩, rfl⟩ _ ⟨⟨y', x'⟩, rfl⟩
  have e1 : ∀ β γ : ι → F, (β ᵥ* D z) ⬝ᵥ γ = tri β (D z) γ :=
    fun β γ => (dotProduct_mulVec β (D z) γ).symm
  have e3 : ∀ β γ : ι → F, β ⬝ᵥ (D z *ᵥ γ) = tri β (D z) γ := fun _ _ => rfl
  have p0 := pol0 b c hQ0 y y'
  have p1 := pol1 b c D hQ1 hbz hcz y (L x')
  have p1' := pol1 b c D hQ1 hbz hcz (L x) y'
  have p2 := pol2 b c D hQ2 hbz hcz h2 (L x) (L x')
  rw [pow_two] at p2
  simp only [Ψ_apply, add_dotProduct, dotProduct_add, e1, e3, tri_mulVec_right, tri_add_left,
    tri_vecMul_left]
  linear_combination p0 + p1 + p1' + p2

include hQ0 hQ1 hQ2 h2 hbz hcz in
/-- **Lemma 3 (Krylov inequality)**, in Gram form. -/
theorem krylov_bound [FiniteDimensional F V] {κ : Type*} [Fintype κ] (yv yv' : κ → V)
    (hinj : ∀ a : κ → F,
      (∀ j, ∑ i, a i * (tri (b (yv i)) (D z ^ 3) (c (yv' j))
        + tri (b (yv' j)) (D z ^ 3) (c (yv i))) = 0) → a = 0) :
    finrank F V + Fintype.card κ
      ≤ Fintype.card ι + finrank F (LinearMap.ker b ⊓ LinearMap.ker c : Submodule F V) := by
  classical
  set L : (κ → F) →ₗ[F] V := Fintype.linearCombination F yv with hL
  have hker : LinearMap.ker (Ψ b c D z L)
      ≤ Submodule.map (LinearMap.inl F V (κ → F)) (LinearMap.ker b ⊓ LinearMap.ker c) := by
    rintro ⟨y, a⟩ hya
    rw [LinearMap.mem_ker, Ψ_apply] at hya
    have hb1 : b y + b (L a) ᵥ* D z = 0 := congrArg Prod.fst hya
    have hc1 : c y + D z *ᵥ c (L a) = 0 := congrArg Prod.snd hya
    have ha : a = 0 := by
      apply hinj
      intro j
      have P := pol2 b c D hQ2 hbz hcz h2 y (yv' j)
      rw [eq_neg_of_add_eq_zero_left hb1, eq_neg_of_add_eq_zero_left hc1] at P
      simp only [tri_neg_left, tri_neg_right, tri_vecMul_left, tri_mulVec_right, ← pow_succ,
        ← pow_succ'] at P
      have hbL : b (L a) = ∑ i, a i • b (yv i) := by
        simp [hL, Fintype.linearCombination_apply, map_sum]
      have hcL : c (L a) = ∑ i, a i • c (yv i) := by
        simp [hL, Fintype.linearCombination_apply, map_sum]
      rw [hbL, hcL, tri_sum_left, tri_sum_right] at P
      simp only [mul_add, Finset.sum_add_distrib]
      linear_combination -P
    subst ha
    simp only [map_zero, zero_vecMul, mulVec_zero, add_zero] at hb1 hc1
    exact ⟨y, ⟨hb1, hc1⟩, rfl⟩
  have r1 := LinearMap.finrank_range_add_finrank_ker (Ψ b c D z L)
  have r2 : finrank F (V × (κ → F)) = finrank F V + Fintype.card κ := by
    simp [Module.finrank_prod]
  have r3 := Submodule.finrank_mono hker
  have r4 := Submodule.finrank_map_le (LinearMap.inl F V (κ → F))
    (LinearMap.ker b ⊓ LinearMap.ker c)
  have r5 := finrank_le_of_isotropic _ (range_isotropic b c D hQ0 hQ1 hQ2 h2 hbz hcz L)
  omega

include hQ0 hQ1 hQ2 h2 hbz hcz in
theorem lagrangian_exists [FiniteDimensional F V]
    (hLag : finrank F V
      = Fintype.card ι + finrank F (LinearMap.ker b ⊓ LinearMap.ker c : Submodule F V))
    (y : V) : ∃ w, b w = b y ᵥ* D z ∧ c w = D z *ᵥ c y := by
  have hle : LinearMap.range (Φ b c) ≤ LinearMap.range (Ψ b c D z LinearMap.id) := by
    rintro _ ⟨y', rfl⟩
    refine ⟨(y', 0), ?_⟩
    rw [Ψ_apply]
    simp [Φ]
  have r1 := LinearMap.finrank_range_add_finrank_ker (Φ b c)
  have r2 : LinearMap.ker (Φ b c) = LinearMap.ker b ⊓ LinearMap.ker c := LinearMap.ker_prod b c
  rw [r2] at r1
  have r5 := finrank_le_of_isotropic _
    (range_isotropic b c D hQ0 hQ1 hQ2 h2 hbz hcz (LinearMap.id : V →ₗ[F] V))
  have heq := Submodule.eq_of_le_of_finrank_le hle (by omega)
  have hmem : Ψ b c D z LinearMap.id (0, y) ∈ LinearMap.range (Φ b c) := by
    rw [heq]; exact ⟨_, rfl⟩
  obtain ⟨w, hw⟩ := hmem
  rw [Ψ_apply] at hw
  simp only [map_zero, zero_add, LinearMap.id_coe, id_eq] at hw
  exact ⟨w, congrArg Prod.fst hw, congrArg Prod.snd hw⟩

include hQ1 hQ2 h2 hbz hcz in
/-- **Lemma A (pointwise cubic identity, degree 5).** -/
theorem pointwise_cubic_5 {y w : V} (hbw : b w = b y ᵥ* D z) (hcw : c w = D z *ᵥ c y) :
    tri (b y) (D z ^ 2 * D y + D z * D y * D z + D y * D z ^ 2) (c y) = 0 := by
  have f1 := hQ2 (z + y + w)
  have f2 := hQ2 (-z + y + w)
  have f3 := hQ2 (z + y + -w)
  have f4 := hQ2 (-z + y + -w)
  have f5 := hQ2 (z + w)
  have f6 := hQ2 (-z + w)
  have g1 := hQ1 (y + w)
  have g2 := hQ1 (-y + w)
  have g3 := hQ1 y
  simp only [map_add, map_neg, hbz, hcz, hbw, hcw, neg_zero, zero_add, pow_two, add_mul,
    mul_add, neg_mul, mul_neg, neg_neg, tri_add_left, tri_add_mid, tri_add_right, tri_neg_left,
    tri_neg_mid, tri_neg_right, tri_vecMul_left, tri_mulVec_right, Matrix.mul_assoc]
    at f1 f2 f3 f4 f5 f6 g1 g2 g3 ⊢
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have key : (4 : F) * (tri (b y) (D z * (D z * D y)) (c y)
      + tri (b y) (D z * (D y * D z)) (c y) + tri (b y) (D y * (D z * D z)) (c y)) = 0 := by
    linear_combination f1 - f2 - f3 + f4 - 2 * f5 + 2 * f6 - 2 * (g1 - g2 - 2 * g3)
  exact (mul_eq_zero.mp key).resolve_left h4

end main

/-- Expansion of `b D³ c` along a line through a point of the endpoint kernel. -/
theorem cubic_expand {z : V} (hbz : b z = 0) (hcz : c z = 0) (y : V) (lam : F) :
    tri (b (z + lam • y)) (D (z + lam • y) ^ 3) (c (z + lam • y))
      = lam ^ 2 * (tri (b y) (D z ^ 3) (c y)
        + lam * tri (b y) (D z ^ 2 * D y + D z * D y * D z + D y * D z ^ 2) (c y)
        + lam ^ 2 * tri (b y) (D z * D y ^ 2 + D y * D z * D y + D y ^ 2 * D z) (c y)
        + lam ^ 3 * tri (b y) (D y ^ 3) (c y)) := by
  have hexp : (D z + lam • D y) ^ 3 = D z ^ 3
      + lam • (D z ^ 2 * D y + D z * D y * D z + D y * D z ^ 2)
      + lam ^ 2 • (D z * D y ^ 2 + D y * D z * D y + D y ^ 2 * D z)
      + lam ^ 3 • D y ^ 3 := by
    simp only [pow_succ, pow_zero, one_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      smul_add, smul_smul, Matrix.mul_assoc]
    module
  simp only [map_add, map_smul, hbz, hcz, zero_add, tri_smul_left, tri_smul_right, hexp,
    tri_add_mid, tri_smul_mid]
  ring

/-! ### The hyperbolic form as a bilinear map, orthogonal complements -/

/-- The hyperbolic form on `F^ι × F^ι`. -/
def hypB : ((ι → F) × (ι → F)) →ₗ[F] ((ι → F) × (ι → F)) →ₗ[F] F :=
  LinearMap.mk₂ F (fun u v => u.1 ⬝ᵥ v.2 + v.1 ⬝ᵥ u.2)
    (by intro u u' v; simp [add_dotProduct, dotProduct_add]; ring)
    (by intro s u v; simp [smul_dotProduct, dotProduct_smul]; ring)
    (by intro u v v'; simp [add_dotProduct, dotProduct_add]; ring)
    (by intro s u v; simp [smul_dotProduct, dotProduct_smul]; ring)

theorem hypB_apply (u v : (ι → F) × (ι → F)) : hypB u v = u.1 ⬝ᵥ v.2 + v.1 ⬝ᵥ u.2 := rfl

theorem hypB_comm (u v : (ι → F) × (ι → F)) : hypB u v = hypB v u := by
  simp only [hypB_apply]; ring

theorem hypB_injective :
    Function.Injective (hypB : ((ι → F) × (ι → F)) →ₗ[F] ((ι → F) × (ι → F)) →ₗ[F] F) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · have := LinearMap.congr_fun hu (0, Pi.single i 1)
    simpa [hypB_apply] using this
  · have := LinearMap.congr_fun hu (Pi.single i 1, 0)
    simpa [hypB_apply] using this

/-- Orthogonal complement for the hyperbolic form. -/
def orth (A : Submodule F ((ι → F) × (ι → F))) : Submodule F ((ι → F) × (ι → F)) :=
  A.dualAnnihilator.comap hypB

theorem mem_orth {A : Submodule F ((ι → F) × (ι → F))} {w : (ι → F) × (ι → F)} :
    w ∈ orth A ↔ ∀ a ∈ A, hypB w a = 0 := by
  simp [orth, Submodule.mem_dualAnnihilator]

theorem finrank_orth (A : Submodule F ((ι → F) × (ι → F))) :
    finrank F (orth A) + finrank F A = 2 * Fintype.card ι := by
  have hW : finrank F ((ι → F) × (ι → F)) = Fintype.card ι + Fintype.card ι := by
    simp [Module.finrank_prod]
  have hdim : finrank F ((ι → F) × (ι → F)) = finrank F (Module.Dual F ((ι → F) × (ι → F))) :=
    Subspace.dual_finrank_eq.symm
  have hsurj : Function.Surjective
      (hypB : ((ι → F) × (ι → F)) →ₗ[F] ((ι → F) × (ι → F)) →ₗ[F] F) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hypB_injective
  let Je : ((ι → F) × (ι → F)) ≃ₗ[F] Module.Dual F ((ι → F) × (ι → F)) :=
    LinearEquiv.ofBijective hypB ⟨hypB_injective, hsurj⟩
  have h1 : orth A = A.dualAnnihilator.map (Je.symm : _ →ₗ[F] _) := by
    rw [← Submodule.comap_equiv_eq_map_symm]
    rfl
  have h2 : finrank F (orth A) = finrank F A.dualAnnihilator := by
    rw [h1]
    exact LinearEquiv.finrank_map_eq Je.symm _
  have h3 := Subspace.finrank_add_finrank_dualAnnihilator_eq A
  omega

/-! ### Powers of the operator `𝒟_z` -/

theorem Dop_pow (z : V) (i : ℕ) (u : (ι → F) × (ι → F)) :
    (Dop D z ^ i) u = (u.1 ᵥ* D z ^ i, D z ^ i *ᵥ u.2) := by
  induction i generalizing u with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    simp only [Dop, LinearMap.coe_mk, AddHom.coe_mk, vecMul_vecMul, mulVec_mulVec]
    rw [← pow_succ', ← pow_succ]

theorem hyp_pow (z : V) (i j : ℕ) (y y' : V) :
    hypB ((Dop D z ^ i) (Φ b c y)) ((Dop D z ^ j) (Φ b c y'))
      = tri (b y) (D z ^ (i + j)) (c y') + tri (b y') (D z ^ (i + j)) (c y) := by
  rw [Dop_pow, Dop_pow, hypB_apply]
  have hΦ : ∀ x : V, Φ b c x = (b x, c x) := fun _ => rfl
  simp only [hΦ, tri]
  rw [← dotProduct_mulVec, mulVec_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← pow_add,
    ← pow_add, add_comm j i]

/-! ### Degree 6: the two-step Krylov inequality -/

section six

variable {z : V}
  (hpol : ∀ k, k ≤ 3 → ∀ y y' : V,
    tri (b y) (D z ^ k) (c y') + tri (b y') (D z ^ k) (c y) = 0)

include hpol in
theorem hyp_zero (i j : ℕ) (hij : i + j ≤ 3) (y y' : V) :
    hypB ((Dop D z ^ i) (Φ b c y)) ((Dop D z ^ j) (Φ b c y')) = 0 := by
  rw [hyp_pow]; exact hpol _ hij y y'

/-- `Ξ₂(y, a, a') = Φ y + 𝒟 Φ (L a) + 𝒟² Φ (L a')`. -/
def Ξ2 {X : Type*} [AddCommGroup X] [Module F X] (z : V) (L : X →ₗ[F] V) :
    ((V × X) × X) →ₗ[F] (ι → F) × (ι → F) :=
  (Ψ b c D z L).comp (LinearMap.fst F (V × X) X) +
    ((Dop D z ^ 2).comp ((Φ b c).comp (L.comp (LinearMap.snd F (V × X) X))))

theorem Ψ_apply' {X : Type*} [AddCommGroup X] [Module F X] (z : V) (L : X →ₗ[F] V) (y : V)
    (x : X) : Ψ b c D z L (y, x) = Φ b c y + (Dop D z ^ 1) (Φ b c (L x)) := by
  simp [Ψ]

theorem Ξ2_apply {X : Type*} [AddCommGroup X] [Module F X] (z : V) (L : X →ₗ[F] V) (y : V)
    (x x' : X) : Ξ2 b c D z L ((y, x), x')
      = Φ b c y + (Dop D z ^ 1) (Φ b c (L x)) + (Dop D z ^ 2) (Φ b c (L x')) := by
  simp [Ξ2, Ψ]

include hpol in
/-- **Krylov inequality for degree 6**, in Gram form. -/
theorem krylov_bound_6 [FiniteDimensional F V] {κ : Type*} [Fintype κ] (yv yv' : κ → V)
    (hinj : ∀ a : κ → F,
      (∀ j, ∑ i, a i * (tri (b (yv i)) (D z ^ 4) (c (yv' j))
        + tri (b (yv' j)) (D z ^ 4) (c (yv i))) = 0) → a = 0) :
    2 * finrank F V + 3 * Fintype.card κ
      ≤ 2 * Fintype.card ι
        + 2 * finrank F (LinearMap.ker b ⊓ LinearMap.ker c : Submodule F V) := by
  classical
  set L : (κ → F) →ₗ[F] V := Fintype.linearCombination F yv with hL
  have hz := hyp_zero b c D hpol
  have h0 : ∀ y : V, Φ b c y = (Dop D z ^ 0) (Φ b c y) := fun y => by simp
  -- pairing of `𝒟² Φ (L a)` with `𝒟² Φ (yv' j)`, and of `𝒟 Φ (L a)` with `𝒟³ Φ (yv' j)`
  have hΦL : ∀ a : κ → F, Φ b c (L a) = ∑ i, a i • Φ b c (yv i) := by
    intro a
    simp [hL, Fintype.linearCombination_apply, map_sum]
  have hG : ∀ (i j : ℕ), i + j = 4 → ∀ (a : κ → F) (k : κ),
      hypB ((Dop D z ^ i) (Φ b c (L a))) ((Dop D z ^ j) (Φ b c (yv' k)))
        = ∑ l, a l * (tri (b (yv l)) (D z ^ 4) (c (yv' k))
          + tri (b (yv' k)) (D z ^ 4) (c (yv l))) := by
    intro i j hij a k
    rw [hΦL]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hyp_pow, hij]
  have hker1 : LinearMap.ker (Ψ b c D z L)
      ≤ Submodule.map (LinearMap.inl F V (κ → F)) (LinearMap.ker b ⊓ LinearMap.ker c) := by
    rintro ⟨y, a⟩ hya
    rw [LinearMap.mem_ker, Ψ_apply'] at hya
    have ha : a = 0 := by
      apply hinj
      intro j
      have := congrArg (fun u => hypB u ((Dop D z ^ 3) (Φ b c (yv' j)))) hya
      simp only [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply] at this
      rw [h0 y, hz 0 3 (by norm_num), zero_add, hG 1 3 rfl] at this
      exact this
    subst ha
    simp only [map_zero, add_zero] at hya
    have hb1 : b y = 0 := congrArg Prod.fst hya
    have hc1 : c y = 0 := congrArg Prod.snd hya
    exact ⟨y, ⟨hb1, hc1⟩, rfl⟩
  have hker2 : LinearMap.ker (Ξ2 b c D z L)
      ≤ Submodule.map ((LinearMap.inl F (V × (κ → F)) (κ → F)).comp
          (LinearMap.inl F V (κ → F))) (LinearMap.ker b ⊓ LinearMap.ker c) := by
    rintro ⟨⟨y, a⟩, a'⟩ hya
    rw [LinearMap.mem_ker, Ξ2_apply] at hya
    have ha' : a' = 0 := by
      apply hinj
      intro j
      have := congrArg (fun u => hypB u ((Dop D z ^ 2) (Φ b c (yv' j)))) hya
      simp only [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply] at this
      rw [h0 y, hz 0 2 (by norm_num), hz 1 2 (by norm_num), zero_add, zero_add,
        hG 2 2 rfl] at this
      exact this
    subst ha'
    have ha : a = 0 := by
      apply hinj
      intro j
      have := congrArg (fun u => hypB u ((Dop D z ^ 3) (Φ b c (yv' j)))) hya
      simp only [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply] at this
      rw [h0 y, hz 0 3 (by norm_num), zero_add, add_zero, hG 1 3 rfl] at this
      exact this
    subst ha
    simp only [map_zero, add_zero] at hya
    have hb1 : b y = 0 := congrArg Prod.fst hya
    have hc1 : c y = 0 := congrArg Prod.snd hya
    exact ⟨y, ⟨hb1, hc1⟩, rfl⟩
  have horth : LinearMap.range (Ξ2 b c D z L) ≤ orth (LinearMap.range (Ψ b c D z L)) := by
    rintro _ ⟨⟨⟨y, a⟩, a'⟩, rfl⟩
    rw [mem_orth]
    rintro _ ⟨⟨y', a''⟩, rfl⟩
    rw [Ξ2_apply, Ψ_apply', h0 y, h0 y']
    simp only [map_add, LinearMap.add_apply]
    rw [hz 0 0 (by norm_num), hz 0 1 (by norm_num), hz 1 0 (by norm_num),
      hz 1 1 (by norm_num), hz 2 0 (by norm_num), hz 2 1 (by norm_num)]
    simp
  have r1 := LinearMap.finrank_range_add_finrank_ker (Ψ b c D z L)
  have r2 := LinearMap.finrank_range_add_finrank_ker (Ξ2 b c D z L)
  have d1 : finrank F (V × (κ → F)) = finrank F V + Fintype.card κ := by
    simp [Module.finrank_prod]
  have d2 : finrank F ((V × (κ → F)) × (κ → F))
      = finrank F V + Fintype.card κ + Fintype.card κ := by
    simp [Module.finrank_prod]
  have k1 := (Submodule.finrank_mono hker1).trans (Submodule.finrank_map_le _ _)
  have k2 := (Submodule.finrank_mono hker2).trans (Submodule.finrank_map_le _ _)
  have o1 := Submodule.finrank_mono horth
  have o2 := finrank_orth (LinearMap.range (Ψ b c D z L))
  omega

end six

/-! ### Line expansions and vanishing of `b D(z)ᵏ c` -/

/-- Expansion of `b D⁴ c` along a line through a point of the endpoint kernel. -/
theorem quartic_expand {z : V} (hbz : b z = 0) (hcz : c z = 0) (y : V) :
    ∃ g2 g3 : F, ∀ lam : F,
    tri (b (z + lam • y)) (D (z + lam • y) ^ 4) (c (z + lam • y))
      = lam ^ 2 * (tri (b y) (D z ^ 4) (c y)
        + lam * tri (b y) (D z ^ 3 * D y + D z ^ 2 * D y * D z + D z * D y * D z ^ 2
            + D y * D z ^ 3) (c y)
        + lam ^ 2 * g2 + lam ^ 3 * g3 + lam ^ 4 * tri (b y) (D y ^ 4) (c y)) := by
  refine ⟨tri (b y) (D z ^ 2 * D y ^ 2 + D z * D y * D z * D y + D z * D y ^ 2 * D z
      + D y * D z ^ 2 * D y + D y * D z * D y * D z + D y ^ 2 * D z ^ 2) (c y),
    tri (b y) (D z * D y ^ 3 + D y * D z * D y ^ 2 + D y ^ 2 * D z * D y + D y ^ 3 * D z) (c y),
    fun lam => ?_⟩
  have hexp : (D z + lam • D y) ^ 4 = D z ^ 4
      + lam • (D z ^ 3 * D y + D z ^ 2 * D y * D z + D z * D y * D z ^ 2 + D y * D z ^ 3)
      + lam ^ 2 • (D z ^ 2 * D y ^ 2 + D z * D y * D z * D y + D z * D y ^ 2 * D z
          + D y * D z ^ 2 * D y + D y * D z * D y * D z + D y ^ 2 * D z ^ 2)
      + lam ^ 3 • (D z * D y ^ 3 + D y * D z * D y ^ 2 + D y ^ 2 * D z * D y + D y ^ 3 * D z)
      + lam ^ 4 • D y ^ 4 := by
    simp only [pow_succ, pow_zero, one_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      smul_add, smul_smul, Matrix.mul_assoc]
    module
  simp only [map_add, map_smul, hbz, hcz, zero_add, tri_smul_left, tri_smul_right, hexp,
    tri_add_mid, tri_smul_mid]
  ring

section q3

variable (hQ3 : ∀ y, tri (b y) (D y ^ 3) (c y) = 0) (h2 : (2 : F) ≠ 0)
  {z : V} (hbz : b z = 0) (hcz : c z = 0)

include hQ3 h2 hbz hcz in
theorem q3 [Infinite F] (y : V) : tri (b y) (D z ^ 3) (c y) = 0 := by
  have hl := fun lam : F => (cubic_expand b c D hbz hcz y lam).symm.trans (hQ3 (z + lam • y))
  rw [hQ3 y] at hl
  set G := tri (b y) (D z ^ 3) (c y)
  set C3 := tri (b y) (D z ^ 2 * D y + D z * D y * D z + D y * D z ^ 2) (c y)
  set C4 := tri (b y) (D z * D y ^ 2 + D y * D z * D y + D y ^ 2 * D z) (c y)
  classical
  have e1 := hl 1
  have e2 := hl (-1)
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset F)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  obtain ⟨hx0, hx1, hxm⟩ := hx
  have e3 := hl x
  have hC3 : C3 = 0 := by
    have : (2 : F) * C3 = 0 := by linear_combination e1 - e2
    exact (mul_eq_zero.mp this).resolve_left h2
  have e3' : G + x ^ 2 * C4 = 0 := by
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero _ hx0
    have : x ^ 2 * (G + x ^ 2 * C4) = 0 := by
      rw [hC3] at e3
      linear_combination e3
    exact (mul_eq_zero.mp this).resolve_left hx2
  have e1' : G + C4 = 0 := by
    rw [hC3] at e1
    linear_combination e1
  have hC4 : C4 = 0 := by
    have hne : x ^ 2 - 1 ≠ 0 := by
      intro h
      have : (x - 1) * (x + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h' | h'
      · exact hx1 (sub_eq_zero.mp h')
      · exact hxm (eq_neg_of_add_eq_zero_left h')
    have : (x ^ 2 - 1) * C4 = 0 := by linear_combination e3' - e1'
    exact (mul_eq_zero.mp this).resolve_left hne
  rw [hC4, add_zero] at e1'
  exact e1'

include hQ3 h2 hbz hcz in
theorem pol3 [Infinite F] (y y' : V) :
    tri (b y) (D z ^ 3) (c y') + tri (b y') (D z ^ 3) (c y) = 0 := by
  have h := q3 b c D hQ3 h2 hbz hcz (y + y')
  have h1 := q3 b c D hQ3 h2 hbz hcz y
  have h2 := q3 b c D hQ3 h2 hbz hcz y'
  simp only [map_add, tri_add_left, tri_add_right] at h
  linear_combination h - h1 - h2

end q3

set_option maxHeartbeats 4000000 in
/-- **Lemma A (pointwise cubic identity, degree 6).** -/
theorem pointwise_cubic_6 (hQ1 : ∀ y, tri (b y) (D y) (c y) = 0)
    (hQ2 : ∀ y, tri (b y) (D y ^ 2) (c y) = 0) (hQ3 : ∀ y, tri (b y) (D y ^ 3) (c y) = 0)
    (h2 : (2 : F) ≠ 0) {z : V} (hbz : b z = 0) (hcz : c z = 0) {y w : V}
    (hbw : b w = b y ᵥ* D z) (hcw : c w = D z *ᵥ c y) :
    tri (b y) (D z ^ 3 * D y + D z ^ 2 * D y * D z + D z * D y * D z ^ 2 + D y * D z ^ 3)
      (c y) = 0 := by
  have f1 := hQ3 (z + y + w)
  have f2 := hQ3 (-z + y + w)
  have f3 := hQ3 (z + y + -w)
  have f4 := hQ3 (-z + y + -w)
  have f5 := hQ3 (z + w)
  have f6 := hQ3 (-z + w)
  have g1 := hQ2 (z + y + w)
  have g2 := hQ2 (-z + y + w)
  have g3 := hQ2 (z + y + -w)
  have g4 := hQ2 (-z + y + -w)
  have g5 := hQ2 (z + y)
  have g6 := hQ2 (-z + y)
  have k1 := hQ1 w
  have e1 := hQ3 (y + w)
  have e2 := hQ3 (y + -w)
  have e3 := hQ3 w
  simp only [map_add, map_neg, hbz, hcz, hbw, hcw, neg_zero, zero_add, pow_succ, pow_zero,
    one_mul, add_mul, mul_add, neg_mul, mul_neg, neg_neg, tri_add_left, tri_add_mid,
    tri_add_right, tri_neg_left, tri_neg_mid, tri_neg_right, tri_vecMul_left, tri_mulVec_right,
    Matrix.mul_assoc]
    at f1 f2 f3 f4 f5 f6 g1 g2 g3 g4 g5 g6 k1 e1 e2 e3 ⊢
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have key : (4 : F) * (tri (b y) (D z * (D z * (D z * D y))) (c y)
      + tri (b y) (D z * (D z * (D y * D z))) (c y)
      + tri (b y) (D z * (D y * (D z * D z))) (c y)
      + tri (b y) (D y * (D z * (D z * D z))) (c y)) = 0 := by
    linear_combination (f1 + f2 - f3 - f4 - 2 * f5 - 2 * f6) - 2 * e1 + 2 * e2 + 4 * e3
      - (g1 - g2 + g3 - g4 - 2 * g5 + 2 * g6) + 4 * k1
  exact (mul_eq_zero.mp key).resolve_left h4

end PermN
