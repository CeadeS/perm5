/-
The Krylov inequalities and the codimension map with the dimension bound for totally
isotropic subspaces as a parameter.  For an arbitrary normal form the bound is `|ι|`
(`PermN/Krylov.lean`); for a symmetric normal form it is `|ι| / 2` (`PermN/Symm.lean`).
The proofs are those of `krylov_bound`, `krylov_bound_6`, `krylov_bound_7` and
`exists_codim_map`, with the one use of the dimension bound replaced by a hypothesis.
-/
import PermN.General
import PermN.Codim

open Matrix Module

namespace PermN

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : Type*} [AddCommGroup V] [Module F V]
  (b c : V →ₗ[F] (ι → F)) (D : V →ₗ[F] Matrix ι ι F)

section five

variable (hQ2 : ∀ y, tri (b y) (D y ^ 2) (c y) = 0) (h2 : (2 : F) ≠ 0)
  {z : V} (hbz : b z = 0) (hcz : c z = 0)

include hQ2 h2 hbz hcz in
/-- The Krylov inequality for degree 5, with a given bound `N` for the dimension of the
range of `Ψ`. -/
theorem krylov_bound_B [FiniteDimensional F V] {κ : Type*} [Fintype κ] (yv yv' : κ → V)
    {N : ℕ} (hN : finrank F (LinearMap.range (Ψ b c D z (Fintype.linearCombination F yv))) ≤ N)
    (hinj : ∀ a : κ → F,
      (∀ j, ∑ i, a i * (tri (b (yv i)) (D z ^ 3) (c (yv' j))
        + tri (b (yv' j)) (D z ^ 3) (c (yv i))) = 0) → a = 0) :
    finrank F V + Fintype.card κ
      ≤ N + finrank F (LinearMap.ker b ⊓ LinearMap.ker c : Submodule F V) := by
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
  omega

end five

/-- There is a bilinear map `L` such that `L z y = 0` forces `𝒟_z Φ(y) ∈ U`, and such that the
rank of `L z` is at most `h - dim U` for `z` in the endpoint kernel. -/
theorem exists_codim_map_B [FiniteDimensional F V] {N : ℕ}
    (hN : ∀ z, b z = 0 → c z = 0 →
      finrank F (LinearMap.range (Ψ b c D z (LinearMap.id : V →ₗ[F] V))) ≤ N) :
    ∃ (q : ℕ) (L : V →ₗ[F] V →ₗ[F] (Fin q → F)),
      (∀ z, b z = 0 → c z = 0 → finrank F (LinearMap.range (L z)) + finrank F V
        ≤ N + finrank F (LinearMap.ker b ⊓ LinearMap.ker c : Submodule F V)) ∧
      (∀ z y, L z y = 0 → ∃ w, b w = b y ᵥ* D z ∧ c w = D z *ᵥ c y) := by
  let U : Submodule F ((ι → F) × (ι → F)) := LinearMap.range (Φ b c)
  let bas := Module.finBasis F (((ι → F) × (ι → F)) ⧸ U)
  let π : ((ι → F) × (ι → F)) →ₗ[F] (Fin (finrank F (((ι → F) × (ι → F)) ⧸ U)) → F) :=
    bas.equivFun.toLinearMap.comp U.mkQ
  have hπ : ∀ x, π x = 0 ↔ x ∈ U := by
    intro x
    simp only [π, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let L : V →ₗ[F] V →ₗ[F] (Fin (finrank F (((ι → F) × (ι → F)) ⧸ U)) → F) :=
    LinearMap.mk₂ F (fun z y => π (Dop D z (Φ b c y)))
      (by intro z z' y; rw [Dop_add_left, map_add])
      (by intro s z y; rw [Dop_smul_left, map_smul])
      (by intro z y y'; rw [map_add, map_add, map_add])
      (by intro s z y; rw [map_smul, map_smul, map_smul])
  have hL : ∀ z y, L z y = π (Dop D z (Φ b c y)) := fun _ _ => rfl
  refine ⟨_, L, ?_, ?_⟩
  · intro z hbz hcz
    set R : Submodule F ((ι → F) × (ι → F)) := LinearMap.range (Ψ b c D z LinearMap.id) with hR
    have hUR : U ≤ R := by
      rintro _ ⟨y, rfl⟩
      refine ⟨(y, 0), ?_⟩
      rw [Ψ_apply]
      simp [Φ]
    have hiso : finrank F R ≤ N := hN z hbz hcz
    have r1 := LinearMap.finrank_range_add_finrank_ker (Φ b c)
    have r2 : LinearMap.ker (Φ b c) = LinearMap.ker b ⊓ LinearMap.ker c := LinearMap.ker_prod b c
    rw [r2] at r1
    -- restriction of `π` to `R`
    let πR : R →ₗ[F] _ := π.domRestrict R
    have r3 := LinearMap.finrank_range_add_finrank_ker πR
    have hrange : LinearMap.range (L z) ≤ LinearMap.range πR := by
      rintro _ ⟨y, rfl⟩
      refine ⟨⟨Dop D z (Φ b c y), ⟨(0, y), ?_⟩⟩, rfl⟩
      rw [Ψ_apply]
      simp [Φ, Dop]
    have r4 := Submodule.finrank_mono hrange
    let j : U →ₗ[F] LinearMap.ker πR :=
      LinearMap.codRestrict (LinearMap.ker πR) (Submodule.inclusion hUR)
        (fun u => by
          rw [LinearMap.mem_ker]
          exact (hπ _).mpr u.2)
    have hj : Function.Injective j := by
      intro u u' h
      have := congrArg (fun x : LinearMap.ker πR => ((x : R) : (ι → F) × (ι → F))) h
      exact Subtype.ext this
    have r5 := LinearMap.finrank_le_finrank_of_injective hj
    have r6 : finrank F U = finrank F (LinearMap.range (Φ b c)) := rfl
    omega
  · intro z y hzy
    rw [hL, hπ] at hzy
    obtain ⟨w, hw⟩ := hzy
    exact ⟨w, congrArg Prod.fst hw, congrArg Prod.snd hw⟩


section six

variable {z : V}
  (hpol : ∀ k, k ≤ 3 → ∀ y y' : V,
    tri (b y) (D z ^ k) (c y') + tri (b y') (D z ^ k) (c y) = 0)

include hpol in
/-- The range of `Ξ₂` is orthogonal to the range of `Ψ`. -/
theorem Ξ2_orth_Ψ {X : Type*} [AddCommGroup X] [Module F X] (L : X →ₗ[F] V) :
    ∀ u ∈ LinearMap.range (Ξ2 b c D z L), ∀ v ∈ LinearMap.range (Ψ b c D z L),
      u.1 ⬝ᵥ v.2 + v.1 ⬝ᵥ u.2 = 0 := by
  have hz := hyp_zero b c D hpol
  have h0 : ∀ y : V, Φ b c y = (Dop D z ^ 0) (Φ b c y) := fun y => by simp
  rintro _ ⟨⟨⟨y, a⟩, a'⟩, rfl⟩ _ ⟨⟨y', a''⟩, rfl⟩
  show hypB (Ξ2 b c D z L ((y, a), a')) (Ψ b c D z L (y', a'')) = 0
  rw [Ξ2_apply, Ψ_apply', h0 y, h0 y']
  simp only [map_add, LinearMap.add_apply]
  rw [hz 0 0 (by norm_num), hz 0 1 (by norm_num), hz 1 0 (by norm_num),
    hz 1 1 (by norm_num), hz 2 0 (by norm_num), hz 2 1 (by norm_num)]
  simp

include hpol in
/-- The Krylov inequality for degree 6, with a given bound `B` for the sum of the
dimensions of the ranges of `Ξ₂` and `Ψ`. -/
theorem krylov_bound_6_B [FiniteDimensional F V] {κ : Type*} [Fintype κ] (yv yv' : κ → V)
    {B : ℕ} (hB : finrank F (LinearMap.range (Ξ2 b c D z (Fintype.linearCombination F yv)))
      + finrank F (LinearMap.range (Ψ b c D z (Fintype.linearCombination F yv))) ≤ B)
    (hinj : ∀ a : κ → F,
      (∀ j, ∑ i, a i * (tri (b (yv i)) (D z ^ 4) (c (yv' j))
        + tri (b (yv' j)) (D z ^ 4) (c (yv i))) = 0) → a = 0) :
    2 * finrank F V + 3 * Fintype.card κ
      ≤ B + 2 * finrank F (LinearMap.ker b ⊓ LinearMap.ker c : Submodule F V) := by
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
  have r1 := LinearMap.finrank_range_add_finrank_ker (Ψ b c D z L)
  have r2 := LinearMap.finrank_range_add_finrank_ker (Ξ2 b c D z L)
  have d1 : finrank F (V × (κ → F)) = finrank F V + Fintype.card κ := by
    simp [Module.finrank_prod]
  have d2 : finrank F ((V × (κ → F)) × (κ → F))
      = finrank F V + Fintype.card κ + Fintype.card κ := by
    simp [Module.finrank_prod]
  have k1 := (Submodule.finrank_mono hker1).trans (Submodule.finrank_map_le _ _)
  have k2 := (Submodule.finrank_mono hker2).trans (Submodule.finrank_map_le _ _)
  omega

end six

section seven

variable {z : V}
  (hpol : ∀ k, k ≤ 4 → ∀ y y' : V,
    tri (b y) (D z ^ k) (c y') + tri (b y') (D z ^ k) (c y) = 0)

include hpol in
/-- The range of `Ξ₂` is totally isotropic in degree 7. -/
theorem Ξ2_isotropic {X : Type*} [AddCommGroup X] [Module F X] (L : X →ₗ[F] V) :
    ∀ u ∈ LinearMap.range (Ξ2 b c D z L), ∀ v ∈ LinearMap.range (Ξ2 b c D z L),
      u.1 ⬝ᵥ v.2 + v.1 ⬝ᵥ u.2 = 0 := by
  have hz := hyp_zero4 b c D hpol
  have h0 : ∀ y : V, Φ b c y = (Dop D z ^ 0) (Φ b c y) := fun y => by simp
  rintro _ ⟨⟨⟨y, a⟩, a'⟩, rfl⟩ _ ⟨⟨⟨y', e⟩, e'⟩, rfl⟩
  show hypB (Ξ2 b c D z L ((y, a), a')) (Ξ2 b c D z L ((y', e), e')) = 0
  rw [Ξ2_apply, Ξ2_apply, h0 y, h0 y']
  simp only [map_add, LinearMap.add_apply]
  rw [hz 0 0 (by norm_num), hz 0 1 (by norm_num), hz 0 2 (by norm_num),
    hz 1 0 (by norm_num), hz 1 1 (by norm_num), hz 1 2 (by norm_num),
    hz 2 0 (by norm_num), hz 2 1 (by norm_num), hz 2 2 (by norm_num)]
  simp

include hpol in
/-- The Krylov inequality for degree 7, with a given bound `N` for the dimension of the
range of `Ξ₂`. -/
theorem krylov_bound_7_B [FiniteDimensional F V] {κ : Type*} [Fintype κ] (yv yv' : κ → V)
    {N : ℕ} (hN : finrank F (LinearMap.range (Ξ2 b c D z (Fintype.linearCombination F yv))) ≤ N)
    (hinj : ∀ a : κ → F,
      (∀ j, ∑ i, a i * (tri (b (yv i)) (D z ^ 5) (c (yv' j))
        + tri (b (yv' j)) (D z ^ 5) (c (yv i))) = 0) → a = 0) :
    finrank F V + 2 * Fintype.card κ
      ≤ N + finrank F (LinearMap.ker b ⊓ LinearMap.ker c : Submodule F V) := by
  classical
  set L : (κ → F) →ₗ[F] V := Fintype.linearCombination F yv with hL
  have hz := hyp_zero4 b c D hpol
  have h0 : ∀ y : V, Φ b c y = (Dop D z ^ 0) (Φ b c y) := fun y => by simp
  have hΦL : ∀ a : κ → F, Φ b c (L a) = ∑ i, a i • Φ b c (yv i) := by
    intro a
    simp [hL, Fintype.linearCombination_apply, map_sum]
  have hG : ∀ (i j : ℕ), i + j = 5 → ∀ (a : κ → F) (k : κ),
      hypB ((Dop D z ^ i) (Φ b c (L a))) ((Dop D z ^ j) (Φ b c (yv' k)))
        = ∑ l, a l * (tri (b (yv l)) (D z ^ 5) (c (yv' k))
          + tri (b (yv' k)) (D z ^ 5) (c (yv l))) := by
    intro i j hij a k
    rw [hΦL]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hyp_pow, hij]
  have hker : LinearMap.ker (Ξ2 b c D z L)
      ≤ Submodule.map ((LinearMap.inl F (V × (κ → F)) (κ → F)).comp
          (LinearMap.inl F V (κ → F))) (LinearMap.ker b ⊓ LinearMap.ker c) := by
    rintro ⟨⟨y, a⟩, a'⟩ hya
    rw [LinearMap.mem_ker, Ξ2_apply] at hya
    have ha' : a' = 0 := by
      apply hinj
      intro j
      have := congrArg (fun u => hypB u ((Dop D z ^ 3) (Φ b c (yv' j)))) hya
      simp only [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply] at this
      rw [h0 y, hz 0 3 (by norm_num), hz 1 3 (by norm_num), zero_add, zero_add,
        hG 2 3 rfl] at this
      exact this
    subst ha'
    have ha : a = 0 := by
      apply hinj
      intro j
      have := congrArg (fun u => hypB u ((Dop D z ^ 4) (Φ b c (yv' j)))) hya
      simp only [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply] at this
      rw [h0 y, hz 0 4 (by norm_num), zero_add, add_zero, hG 1 4 rfl] at this
      exact this
    subst ha
    simp only [map_zero, add_zero] at hya
    have hb1 : b y = 0 := congrArg Prod.fst hya
    have hc1 : c y = 0 := congrArg Prod.snd hya
    exact ⟨y, ⟨hb1, hc1⟩, rfl⟩
  have r2 := LinearMap.finrank_range_add_finrank_ker (Ξ2 b c D z L)
  have d2 : finrank F ((V × (κ → F)) × (κ → F))
      = finrank F V + Fintype.card κ + Fintype.card κ := by
    simp [Module.finrank_prod]
  have k2 := (Submodule.finrank_mono hker).trans (Submodule.finrank_map_le _ _)
  omega

end seven

section four

variable {z : V}
  (hpol : ∀ k, k ≤ 1 → ∀ y y' : V,
    tri (b y) (D z ^ k) (c y') + tri (b y') (D z ^ k) (c y) = 0)

include hpol in
/-- In degree 4 the range of `Φ` is orthogonal to the range of `Ψ`. -/
theorem Φ_orth_Ψ {X : Type*} [AddCommGroup X] [Module F X] (L : X →ₗ[F] V) :
    ∀ u ∈ LinearMap.range (Φ b c), ∀ v ∈ LinearMap.range (Ψ b c D z L),
      u.1 ⬝ᵥ v.2 + v.1 ⬝ᵥ u.2 = 0 := by
  have hz : ∀ i j, i + j ≤ 1 → ∀ y y' : V,
      hypB ((Dop D z ^ i) (Φ b c y)) ((Dop D z ^ j) (Φ b c y')) = 0 := by
    intro i j hij y y'
    rw [hyp_pow]; exact hpol _ hij y y'
  have h0 : ∀ y : V, Φ b c y = (Dop D z ^ 0) (Φ b c y) := fun y => by simp
  rintro _ ⟨y, rfl⟩ _ ⟨⟨y', a⟩, rfl⟩
  show hypB (Φ b c y) (Ψ b c D z L (y', a)) = 0
  rw [Ψ_apply', h0 y, h0 y']
  simp only [map_add]
  rw [hz 0 0 (by norm_num), hz 0 1 (by norm_num)]
  simp

include hpol in
/-- The Krylov inequality for degree 4, with a given bound `B` for the sum of the
dimensions of the ranges of `Φ` and `Ψ`. -/
theorem krylov_bound_4_B [FiniteDimensional F V] {κ : Type*} [Fintype κ] (yv yv' : κ → V)
    {B : ℕ} (hB : finrank F (LinearMap.range (Φ b c))
      + finrank F (LinearMap.range (Ψ b c D z (Fintype.linearCombination F yv))) ≤ B)
    (hinj : ∀ a : κ → F,
      (∀ j, ∑ i, a i * (tri (b (yv i)) (D z ^ 2) (c (yv' j))
        + tri (b (yv' j)) (D z ^ 2) (c (yv i))) = 0) → a = 0) :
    2 * finrank F V + Fintype.card κ
      ≤ B + 2 * finrank F (LinearMap.ker b ⊓ LinearMap.ker c : Submodule F V) := by
  classical
  set L : (κ → F) →ₗ[F] V := Fintype.linearCombination F yv with hL
  have hz : ∀ i j, i + j ≤ 1 → ∀ y y' : V,
      hypB ((Dop D z ^ i) (Φ b c y)) ((Dop D z ^ j) (Φ b c y')) = 0 := by
    intro i j hij y y'
    rw [hyp_pow]; exact hpol _ hij y y'
  have h0 : ∀ y : V, Φ b c y = (Dop D z ^ 0) (Φ b c y) := fun y => by simp
  have hΦL : ∀ a : κ → F, Φ b c (L a) = ∑ i, a i • Φ b c (yv i) := by
    intro a
    simp [hL, Fintype.linearCombination_apply, map_sum]
  have hG : ∀ (a : κ → F) (k : κ),
      hypB ((Dop D z ^ 1) (Φ b c (L a))) ((Dop D z ^ 1) (Φ b c (yv' k)))
        = ∑ l, a l * (tri (b (yv l)) (D z ^ 2) (c (yv' k))
          + tri (b (yv' k)) (D z ^ 2) (c (yv l))) := by
    intro a k
    rw [hΦL]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hyp_pow]
  have hker : LinearMap.ker (Ψ b c D z L)
      ≤ Submodule.map (LinearMap.inl F V (κ → F)) (LinearMap.ker b ⊓ LinearMap.ker c) := by
    rintro ⟨y, a⟩ hya
    rw [LinearMap.mem_ker, Ψ_apply'] at hya
    have ha : a = 0 := by
      apply hinj
      intro j
      have := congrArg (fun u => hypB u ((Dop D z ^ 1) (Φ b c (yv' j)))) hya
      simp only [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply] at this
      rw [h0 y, hz 0 1 (by norm_num), zero_add, hG] at this
      exact this
    subst ha
    simp only [map_zero, add_zero] at hya
    have hb1 : b y = 0 := congrArg Prod.fst hya
    have hc1 : c y = 0 := congrArg Prod.snd hya
    exact ⟨y, ⟨hb1, hc1⟩, rfl⟩
  have r1 := LinearMap.finrank_range_add_finrank_ker (Ψ b c D z L)
  have r0 := LinearMap.finrank_range_add_finrank_ker (Φ b c)
  have r0' : LinearMap.ker (Φ b c) = LinearMap.ker b ⊓ LinearMap.ker c := LinearMap.ker_prod b c
  rw [r0'] at r0
  have d1 : finrank F (V × (κ → F)) = finrank F V + Fintype.card κ := by
    simp [Module.finrank_prod]
  have k1 := (Submodule.finrank_mono hker).trans (Submodule.finrank_map_le _ _)
  omega

end four

end PermN
