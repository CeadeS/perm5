/-
Symmetric determinantal representations.

For a symmetric regular representation the normal form has `c = M b` and `D M = M Dᵀ` with a
nonsingular symmetric matrix `M`.  Then all the subspaces in the Krylov argument lie in the
graph of `M`, and a totally isotropic subspace of this graph has dimension at most `|ι| / 2`
instead of `|ι|`.  The files `PermN/Budget.lean` and the main files take the dimension bound
as a parameter; this file gives the bounds in the general and in the symmetric case.
-/
import PermN.Budget
import PermN.SchurHom

open Matrix Module

namespace PermN

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : Type*} [AddCommGroup V] [Module F V]
  (b c : V →ₗ[F] (ι → F)) (D : V →ₗ[F] Matrix ι ι F)

/-! ### Budgets -/

/-- Dimension bound for degree 4. -/
structure Budget4 (B : ℕ) : Prop where
  lin : ∀ z, b z = 0 → c z = 0 → ∀ (κ : Type) [Fintype κ] (yv : κ → V),
    finrank F (LinearMap.range (Φ b c))
      + finrank F (LinearMap.range (Ψ b c D z (Fintype.linearCombination F yv))) ≤ B

/-- Dimension bound for degree 5: the ranges of `Ψ` have dimension at most `N`. -/
structure Budget5 (N : ℕ) : Prop where
  id : ∀ z, b z = 0 → c z = 0 →
    finrank F (LinearMap.range (Ψ b c D z (LinearMap.id : V →ₗ[F] V))) ≤ N
  lin : ∀ z, b z = 0 → c z = 0 → ∀ (κ : Type) [Fintype κ] (yv : κ → V),
    finrank F (LinearMap.range (Ψ b c D z (Fintype.linearCombination F yv))) ≤ N

/-- Dimension bound for degree 6. -/
structure Budget6 (B : ℕ) : Prop where
  id : ∀ z, b z = 0 → c z = 0 →
    2 * finrank F (LinearMap.range (Ψ b c D z (LinearMap.id : V →ₗ[F] V))) ≤ B
  lin : ∀ z, b z = 0 → c z = 0 → ∀ (κ : Type) [Fintype κ] (yv : κ → V),
    finrank F (LinearMap.range (Ξ2 b c D z (Fintype.linearCombination F yv)))
      + finrank F (LinearMap.range (Ψ b c D z (Fintype.linearCombination F yv))) ≤ B

/-- Dimension bound for degree 7. -/
structure Budget7 (N : ℕ) : Prop where
  id : ∀ z, b z = 0 → c z = 0 →
    finrank F (LinearMap.range (Ψ b c D z (LinearMap.id : V →ₗ[F] V))) ≤ N
  lin : ∀ z, b z = 0 → c z = 0 → ∀ (κ : Type) [Fintype κ] (yv : κ → V),
    finrank F (LinearMap.range (Ξ2 b c D z (Fintype.linearCombination F yv))) ≤ N

/-- The range of `Ψ` is totally isotropic. -/
theorem Ψ_isotropic {z : V}
    (hpol : ∀ k, k ≤ 2 → ∀ y y' : V,
      tri (b y) (D z ^ k) (c y') + tri (b y') (D z ^ k) (c y) = 0)
    {X : Type*} [AddCommGroup X] [Module F X] (L : X →ₗ[F] V) :
    ∀ u ∈ LinearMap.range (Ψ b c D z L), ∀ v ∈ LinearMap.range (Ψ b c D z L),
      u.1 ⬝ᵥ v.2 + v.1 ⬝ᵥ u.2 = 0 := by
  have hz : ∀ i j, i + j ≤ 2 → ∀ y y' : V,
      hypB ((Dop D z ^ i) (Φ b c y)) ((Dop D z ^ j) (Φ b c y')) = 0 := by
    intro i j hij y y'
    rw [hyp_pow]; exact hpol _ hij y y'
  have h0 : ∀ y : V, Φ b c y = (Dop D z ^ 0) (Φ b c y) := fun y => by simp
  rintro _ ⟨⟨y, a⟩, rfl⟩ _ ⟨⟨y', a'⟩, rfl⟩
  show hypB (Ψ b c D z L (y, a)) (Ψ b c D z L (y', a')) = 0
  rw [Ψ_apply', Ψ_apply', h0 y, h0 y']
  simp only [map_add, LinearMap.add_apply]
  rw [hz 0 0 (by norm_num), hz 0 1 (by norm_num), hz 1 0 (by norm_num), hz 1 1 (by norm_num)]
  simp

section ordinary

/-- The general case in degree 4: the bound is `2 |ι|`. -/
theorem budget4_ord
    (hpol : ∀ z, b z = 0 → c z = 0 → ∀ k, k ≤ 1 → ∀ y y' : V,
      tri (b y) (D z ^ k) (c y') + tri (b y') (D z ^ k) (c y) = 0) :
    Budget4 b c D (2 * Fintype.card ι) := by
  refine ⟨fun z hb hc κ _ yv => ?_⟩
  have horth : LinearMap.range (Φ b c)
      ≤ orth (LinearMap.range (Ψ b c D z (Fintype.linearCombination F yv))) := by
    intro u hu
    rw [mem_orth]
    intro v hv
    exact Φ_orth_Ψ b c D (hpol z hb hc) _ u hu v hv
  have o1 := Submodule.finrank_mono horth
  have o2 := finrank_orth (LinearMap.range (Ψ b c D z (Fintype.linearCombination F yv)))
  omega

/-- The general case in degree 5: the bound is `|ι|`. -/
theorem budget5_ord
    (hpol : ∀ z, b z = 0 → c z = 0 → ∀ k, k ≤ 2 → ∀ y y' : V,
      tri (b y) (D z ^ k) (c y') + tri (b y') (D z ^ k) (c y) = 0) :
    Budget5 b c D (Fintype.card ι) :=
  ⟨fun z hb hc => finrank_le_of_isotropic _ (Ψ_isotropic b c D (hpol z hb hc) _),
   fun z hb hc _ _ _ => finrank_le_of_isotropic _ (Ψ_isotropic b c D (hpol z hb hc) _)⟩

/-- The general case in degree 6: the bound is `2 |ι|`. -/
theorem budget6_ord
    (hpol : ∀ z, b z = 0 → c z = 0 → ∀ k, k ≤ 3 → ∀ y y' : V,
      tri (b y) (D z ^ k) (c y') + tri (b y') (D z ^ k) (c y) = 0) :
    Budget6 b c D (2 * Fintype.card ι) := by
  refine ⟨fun z hb hc => ?_, fun z hb hc κ _ yv => ?_⟩
  · have := finrank_le_of_isotropic _
      (Ψ_isotropic b c D (fun k hk => hpol z hb hc k (by omega)) (LinearMap.id : V →ₗ[F] V))
    omega
  · have horth : LinearMap.range (Ξ2 b c D z (Fintype.linearCombination F yv))
        ≤ orth (LinearMap.range (Ψ b c D z (Fintype.linearCombination F yv))) := by
      intro u hu
      rw [mem_orth]
      intro v hv
      exact Ξ2_orth_Ψ b c D (hpol z hb hc) _ u hu v hv
    have o1 := Submodule.finrank_mono horth
    have o2 := finrank_orth (LinearMap.range (Ψ b c D z (Fintype.linearCombination F yv)))
    omega

/-- The general case in degree 7: the bound is `|ι|`. -/
theorem budget7_ord
    (hpol : ∀ z, b z = 0 → c z = 0 → ∀ k, k ≤ 4 → ∀ y y' : V,
      tri (b y) (D z ^ k) (c y') + tri (b y') (D z ^ k) (c y) = 0) :
    Budget7 b c D (Fintype.card ι) :=
  ⟨fun z hb hc => finrank_le_of_isotropic _
      (Ψ_isotropic b c D (fun k hk => hpol z hb hc k (by omega)) _),
   fun z hb hc _ _ _ => finrank_le_of_isotropic _ (Ξ2_isotropic b c D (hpol z hb hc) _)⟩

end ordinary

/-! ### The graph of a symmetric matrix -/

/-- The graph of `M`. -/
def Gam (M : Matrix ι ι F) : Submodule F ((ι → F) × (ι → F)) where
  carrier := {w | w.2 = M *ᵥ w.1}
  add_mem' := by
    intro u v hu hv
    simp only [Set.mem_setOf_eq] at hu hv ⊢
    rw [Prod.snd_add, Prod.fst_add, hu, hv, mulVec_add]
  zero_mem' := by simp
  smul_mem' := by
    intro s u hu
    simp only [Set.mem_setOf_eq] at hu ⊢
    rw [Prod.smul_snd, Prod.smul_fst, hu, mulVec_smul]

theorem mem_Gam {M : Matrix ι ι F} {w : (ι → F) × (ι → F)} : w ∈ Gam M ↔ w.2 = M *ᵥ w.1 :=
  Iff.rfl

/-- Two subspaces of the graph of a nonsingular symmetric matrix that are orthogonal for the
hyperbolic form have dimensions with sum at most `|ι|`. -/
theorem sym_pair_bound (h2 : (2 : F) ≠ 0) (M : Matrix ι ι F) (hM : Mᵀ = M)
    (hinj : Function.Injective M.mulVec) (A B : Submodule F ((ι → F) × (ι → F)))
    (hA : A ≤ Gam M) (hB : B ≤ Gam M)
    (h : ∀ a ∈ A, ∀ b ∈ B, a.1 ⬝ᵥ b.2 + b.1 ⬝ᵥ a.2 = 0) :
    finrank F A + finrank F B ≤ Fintype.card ι := by
  have key : ∀ a ∈ A, ∀ b ∈ B, a.1 ⬝ᵥ (M *ᵥ b.1) = 0 := by
    intro a ha b hb
    have h1 := h a ha b hb
    rw [mem_Gam.mp (hA ha), mem_Gam.mp (hB hb)] at h1
    have h3 : b.1 ⬝ᵥ (M *ᵥ a.1) = a.1 ⬝ᵥ (M *ᵥ b.1) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]
    rw [h3] at h1
    have : (2 : F) * (a.1 ⬝ᵥ (M *ᵥ b.1)) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp this).resolve_left h2
  let g : (A × B) →ₗ[F] (ι → F) × (ι → F) :=
    { toFun := fun p => ((p.1 : (ι → F) × (ι → F)).1, M *ᵥ (p.2 : (ι → F) × (ι → F)).1)
      map_add' := fun p q => by simp [mulVec_add]
      map_smul' := fun s p => by simp [mulVec_smul] }
  have hg : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hp
    have e1 : a.1 = 0 := congrArg Prod.fst hp
    have e2 : M *ᵥ b.1 = 0 := congrArg Prod.snd hp
    have e3 : b.1 = 0 := hinj (by rw [e2, mulVec_zero])
    have ha2 : a.2 = 0 := by rw [mem_Gam.mp (hA ha), e1, mulVec_zero]
    have hb2 : b.2 = 0 := by rw [mem_Gam.mp (hB hb), e3, mulVec_zero]
    refine Prod.ext (Subtype.ext (Prod.ext e1 ha2)) (Subtype.ext (Prod.ext e3 hb2))
  have h1 := finrank_le_of_isotropic (LinearMap.range g) (by
    rintro _ ⟨⟨a, b⟩, rfl⟩ _ ⟨⟨a', b'⟩, rfl⟩
    show (a : (ι → F) × (ι → F)).1 ⬝ᵥ (M *ᵥ (b' : (ι → F) × (ι → F)).1)
      + (a' : (ι → F) × (ι → F)).1 ⬝ᵥ (M *ᵥ (b : (ι → F) × (ι → F)).1) = 0
    rw [key a a.2 b' b'.2, key a' a'.2 b b.2, add_zero])
  have h3 := LinearMap.finrank_range_of_inj hg
  have h4 : finrank F (A × B) = finrank F A + finrank F B := Module.finrank_prod
  omega

section symmetric

variable (M : Matrix ι ι F) (hc : ∀ y, c y = M *ᵥ b y) (hD : ∀ z, D z * M = M * (D z)ᵀ)

include hc in
theorem Φ_mem_Gam (y : V) : Φ b c y ∈ Gam M := by
  show c y = M *ᵥ b y
  exact hc y

include hD in
theorem Dop_mem_Gam (z : V) (k : ℕ) {u : (ι → F) × (ι → F)} (hu : u ∈ Gam M) :
    (Dop D z ^ k) u ∈ Gam M := by
  induction k generalizing u with
  | zero => simpa using hu
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply]
    apply ih
    show D z *ᵥ u.2 = M *ᵥ (u.1 ᵥ* D z)
    rw [mem_Gam.mp hu, mulVec_mulVec, hD, ← mulVec_mulVec, mulVec_transpose]

include hc hD in
theorem range_Ψ_le_Gam (z : V) {X : Type*} [AddCommGroup X] [Module F X] (L : X →ₗ[F] V) :
    LinearMap.range (Ψ b c D z L) ≤ Gam M := by
  rintro _ ⟨⟨y, x⟩, rfl⟩
  rw [Ψ_apply']
  exact (Gam M).add_mem (Φ_mem_Gam b c M hc y) (Dop_mem_Gam D M hD z 1 (Φ_mem_Gam b c M hc _))

include hc hD in
theorem range_Ξ2_le_Gam (z : V) {X : Type*} [AddCommGroup X] [Module F X] (L : X →ₗ[F] V) :
    LinearMap.range (Ξ2 b c D z L) ≤ Gam M := by
  rintro _ ⟨⟨⟨y, x⟩, x'⟩, rfl⟩
  rw [Ξ2_apply]
  exact (Gam M).add_mem ((Gam M).add_mem (Φ_mem_Gam b c M hc y)
    (Dop_mem_Gam D M hD z 1 (Φ_mem_Gam b c M hc _))) (Dop_mem_Gam D M hD z 2 (Φ_mem_Gam b c M hc _))

variable (h2 : (2 : F) ≠ 0) (hM : Mᵀ = M) (hinj : Function.Injective M.mulVec)

include hc in
theorem range_Φ_le_Gam : LinearMap.range (Φ b c) ≤ Gam M := by
  rintro _ ⟨y, rfl⟩
  exact Φ_mem_Gam b c M hc y

include hc hD h2 hM hinj in
/-- The symmetric case in degree 4: the bound is `|ι|`. -/
theorem budget4_sym
    (hpol : ∀ z, b z = 0 → c z = 0 → ∀ k, k ≤ 1 → ∀ y y' : V,
      tri (b y) (D z ^ k) (c y') + tri (b y') (D z ^ k) (c y) = 0) :
    Budget4 b c D (Fintype.card ι) :=
  ⟨fun z hb hcz κ _ yv => sym_pair_bound h2 M hM hinj _ _ (range_Φ_le_Gam b c M hc)
    (range_Ψ_le_Gam b c D M hc hD z (Fintype.linearCombination F yv))
    (Φ_orth_Ψ b c D (hpol z hb hcz) _)⟩

include hc hD h2 hM hinj in
/-- The symmetric case in degree 5: the bound is `|ι| / 2`. -/
theorem budget5_sym
    (hpol : ∀ z, b z = 0 → c z = 0 → ∀ k, k ≤ 2 → ∀ y y' : V,
      tri (b y) (D z ^ k) (c y') + tri (b y') (D z ^ k) (c y) = 0) :
    Budget5 b c D (Fintype.card ι / 2) := by
  refine ⟨fun z hb hcz => ?_, fun z hb hcz κ _ yv => ?_⟩
  · have := sym_pair_bound h2 M hM hinj _ _
      (range_Ψ_le_Gam b c D M hc hD z (LinearMap.id : V →ₗ[F] V))
      (range_Ψ_le_Gam b c D M hc hD z (LinearMap.id : V →ₗ[F] V))
      (Ψ_isotropic b c D (hpol z hb hcz) _)
    omega
  · have := sym_pair_bound h2 M hM hinj _ _
      (range_Ψ_le_Gam b c D M hc hD z (Fintype.linearCombination F yv))
      (range_Ψ_le_Gam b c D M hc hD z (Fintype.linearCombination F yv))
      (Ψ_isotropic b c D (hpol z hb hcz) _)
    omega

include hc hD h2 hM hinj in
/-- The symmetric case in degree 6: the bound is `|ι|`. -/
theorem budget6_sym
    (hpol : ∀ z, b z = 0 → c z = 0 → ∀ k, k ≤ 3 → ∀ y y' : V,
      tri (b y) (D z ^ k) (c y') + tri (b y') (D z ^ k) (c y) = 0) :
    Budget6 b c D (Fintype.card ι) := by
  refine ⟨fun z hb hcz => ?_, fun z hb hcz κ _ yv => ?_⟩
  · have := sym_pair_bound h2 M hM hinj _ _
      (range_Ψ_le_Gam b c D M hc hD z (LinearMap.id : V →ₗ[F] V))
      (range_Ψ_le_Gam b c D M hc hD z (LinearMap.id : V →ₗ[F] V))
      (Ψ_isotropic b c D (fun k hk => hpol z hb hcz k (by omega)) _)
    omega
  · exact sym_pair_bound h2 M hM hinj _ _
      (range_Ξ2_le_Gam b c D M hc hD z (Fintype.linearCombination F yv))
      (range_Ψ_le_Gam b c D M hc hD z (Fintype.linearCombination F yv))
      (Ξ2_orth_Ψ b c D (hpol z hb hcz) _)

include hc hD h2 hM hinj in
/-- The symmetric case in degree 7: the bound is `|ι| / 2`. -/
theorem budget7_sym
    (hpol : ∀ z, b z = 0 → c z = 0 → ∀ k, k ≤ 4 → ∀ y y' : V,
      tri (b y) (D z ^ k) (c y') + tri (b y') (D z ^ k) (c y) = 0) :
    Budget7 b c D (Fintype.card ι / 2) := by
  refine ⟨fun z hb hcz => ?_, fun z hb hcz κ _ yv => ?_⟩
  · have := sym_pair_bound h2 M hM hinj _ _
      (range_Ψ_le_Gam b c D M hc hD z (LinearMap.id : V →ₗ[F] V))
      (range_Ψ_le_Gam b c D M hc hD z (LinearMap.id : V →ₗ[F] V))
      (Ψ_isotropic b c D (fun k hk => hpol z hb hcz k (by omega)) _)
    omega
  · have := sym_pair_bound h2 M hM hinj _ _
      (range_Ξ2_le_Gam b c D M hc hD z (Fintype.linearCombination F yv))
      (range_Ξ2_le_Gam b c D M hc hD z (Fintype.linearCombination F yv))
      (Ξ2_isotropic b c D (hpol z hb hcz) _)
    omega

end symmetric

end PermN
