/-
Lemma 3 (endpoint-kernel Krylov inequality) and Lemma 4 (Lagrangian cubic lemma),
in abstract form for linear maps `b, c : V → F^ι`, `D : V → M_ι(F)`.
-/
import Perm5.Basic

open Matrix Module

set_option linter.unusedSectionVars false

namespace Perm5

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

include hQ0 hQ1 hQ2 h2 hbz hcz in
/-- **Lemma 4 (Lagrangian cubic lemma).** -/
theorem lagrangian_cubic [FiniteDimensional F V]
    (hLag : finrank F V
      = Fintype.card ι + finrank F (LinearMap.ker b ⊓ LinearMap.ker c : Submodule F V))
    (y : V) :
    tri (b y) (D z ^ 2 * D y + D z * D y * D z + D y * D z ^ 2) (c y) = 0 := by
  obtain ⟨w, hbw, hcw⟩ := lagrangian_exists b c D hQ0 hQ1 hQ2 h2 hbz hcz hLag y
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

end Perm5
