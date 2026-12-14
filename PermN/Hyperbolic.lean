/-
The codimension-one case: a totally isotropic subspace `U` of dimension `h - 1` in the
hyperbolic space `F^h × F^h` has `U^⊥ = U ⊕ ⟨e, f⟩` for a hyperbolic pair `e, f`
(Lemma B1), and the resulting global bilinear form (Lemma B2).
-/
import PermN.Krylov

open Matrix Module

set_option linter.unusedSectionVars false

namespace PermN

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An isotropic vector in `U^⊥ \ U`, found in the first Lagrangian `F^h × 0`. -/
theorem exists_isotropic_ext (U : Submodule F ((ι → F) × (ι → F)))
    (hdim : finrank F U + 1 = Fintype.card ι) :
    ∃ e : (ι → F) × (ι → F), e ∈ orth U ∧ hypB e e = 0 ∧ e ∉ U := by
  let π2 : U →ₗ[F] (ι → F) := (LinearMap.snd F (ι → F) (ι → F)).comp U.subtype
  let T : (ι → F) →ₗ[F] Module.Dual F (LinearMap.range π2) :=
    LinearMap.mk₂ F (fun β (γ : LinearMap.range π2) => β ⬝ᵥ (γ : ι → F))
      (by intro β β' γ; simp [add_dotProduct])
      (by intro s β γ; simp [smul_dotProduct])
      (by intro β γ γ'; simp [dotProduct_add])
      (by intro s β γ; simp [dotProduct_smul])
  have r1 := LinearMap.finrank_range_add_finrank_ker T
  have hr : finrank F (LinearMap.range T) ≤ finrank F (LinearMap.range π2) := by
    have := Submodule.finrank_le (LinearMap.range T)
    rwa [Subspace.dual_finrank_eq] at this
  have r2 := LinearMap.finrank_range_add_finrank_ker π2
  have hcard : finrank F (ι → F) = Fintype.card ι := by simp
  by_contra hno
  push Not at hno
  have hall : ∀ β ∈ LinearMap.ker T, ((β, 0) : (ι → F) × (ι → F)) ∈ U := by
    intro β hβ
    apply hno
    · rw [mem_orth]
      intro u hu
      have := LinearMap.congr_fun (LinearMap.mem_ker.mp hβ) ⟨u.2, ⟨⟨u, hu⟩, rfl⟩⟩
      simpa [hypB_apply, T] using this
    · simp [hypB_apply]
  let j : LinearMap.ker T →ₗ[F] LinearMap.ker π2 :=
    LinearMap.codRestrict (LinearMap.ker π2)
      (LinearMap.codRestrict U
        ((LinearMap.inl F (ι → F) (ι → F)).comp (LinearMap.ker T).subtype)
        (fun β => hall β.1 β.2))
      (fun β => LinearMap.mem_ker.mpr rfl)
  have hj : Function.Injective j := by
    intro β β' h
    have := congrArg (fun x : LinearMap.ker π2 => ((x : U) : (ι → F) × (ι → F)).1) h
    exact Subtype.ext this
  have := LinearMap.finrank_le_finrank_of_injective hj
  omega

/-- **Lemma B1.**  The hyperbolic pair spanning `U^⊥` modulo `U`. -/
theorem hyperbolic_pair (h2 : (2 : F) ≠ 0) (U : Submodule F ((ι → F) × (ι → F)))
    (hiso : ∀ u ∈ U, ∀ v ∈ U, hypB u v = 0) (hdim : finrank F U + 1 = Fintype.card ι) :
    ∃ e f : (ι → F) × (ι → F), e ∈ orth U ∧ f ∈ orth U ∧ hypB e e = 0 ∧ hypB f f = 0 ∧
      hypB e f = 1 ∧ ∀ w ∈ orth U, w - hypB w f • e - hypB w e • f ∈ U := by
  obtain ⟨e, heU, hee, heN⟩ := exists_isotropic_ext U hdim
  have heU' := mem_orth.mp heU
  have oU := finrank_orth U
  -- U ⊔ ⟨e⟩ is strictly larger than U
  have hlt1 : U < U ⊔ Submodule.span F {e} := by
    refine lt_of_le_of_ne le_sup_left fun h => heN ?_
    rw [h]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self e)
  have f1 := Submodule.finrank_lt_finrank_of_lt hlt1
  have o1 := finrank_orth (U ⊔ Submodule.span F {e})
  -- a vector of `U^⊥` pairing nontrivially with `e`
  have hg : ∃ g ∈ orth U, hypB e g ≠ 0 := by
    by_contra hno
    push Not at hno
    have hle : orth U ≤ orth (U ⊔ Submodule.span F {e}) := by
      intro g hgU
      rw [mem_orth]
      intro a ha
      obtain ⟨u, hu, x, hx, rfl⟩ := Submodule.mem_sup.mp ha
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hx
      have h1 := mem_orth.mp hgU u hu
      have h2' := hno g hgU
      rw [hypB_comm] at h2'
      simp [h1, h2']
    have := Submodule.finrank_mono hle
    omega
  obtain ⟨g, hgU, hge⟩ := hg
  set g' := (hypB e g)⁻¹ • g with hg'
  have hg'U : g' ∈ orth U := Submodule.smul_mem _ _ hgU
  have heg' : hypB e g' = 1 := by
    simp [hg', inv_mul_cancel₀ hge]
  have hg'e : hypB g' e = 1 := by rw [hypB_comm]; exact heg'
  set f := g' - ((2 : F)⁻¹ * hypB g' g') • e with hf
  have hfU : f ∈ orth U := Submodule.sub_mem _ hg'U (Submodule.smul_mem _ _ heU)
  have hef : hypB e f = 1 := by
    simp [hf, heg', hee]
  have hfe : hypB f e = 1 := by rw [hypB_comm]; exact hef
  have hff : hypB f f = 0 := by
    simp only [hf, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      heg', hg'e, hee]
    field_simp
    ring
  have hfU' := mem_orth.mp hfU
  refine ⟨e, f, heU, hfU, hee, hff, hef, ?_⟩
  -- U ⊔ ⟨e⟩ ⊔ ⟨f⟩ is strictly larger again
  have hfN : f ∉ U ⊔ Submodule.span F {e} := by
    intro hmem
    obtain ⟨u, hu, x, hx, hsum⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have : hypB e f = 0 := by
      rw [← hsum]
      simp [heU' u hu, hee]
    rw [hef] at this
    exact one_ne_zero this
  have hlt2 : U ⊔ Submodule.span F {e} < U ⊔ Submodule.span F {e} ⊔ Submodule.span F {f} := by
    refine lt_of_le_of_ne le_sup_left fun h => hfN ?_
    rw [h]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self f)
  have f2 := Submodule.finrank_lt_finrank_of_lt hlt2
  have o2 := finrank_orth (U ⊔ Submodule.span F {e} ⊔ Submodule.span F {f})
  have hUle : U ≤ orth (U ⊔ Submodule.span F {e} ⊔ Submodule.span F {f}) := by
    intro u hu
    rw [mem_orth]
    intro a ha
    obtain ⟨a1, ha1, x, hx, rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨u', hu', x', hx', rfl⟩ := Submodule.mem_sup.mp ha1
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨s', rfl⟩ := Submodule.mem_span_singleton.mp hx'
    have h1 := hiso u hu u' hu'
    have h3 : hypB u e = 0 := by rw [hypB_comm]; exact heU' u hu
    have h4 : hypB u f = 0 := by rw [hypB_comm]; exact hfU' u hu
    simp [h1, h3, h4]
  have hUeq : U = orth (U ⊔ Submodule.span F {e} ⊔ Submodule.span F {f}) :=
    Submodule.eq_of_le_of_finrank_le hUle (by omega)
  intro w hw
  have hw' := mem_orth.mp hw
  rw [hUeq, mem_orth]
  intro a ha
  obtain ⟨a1, ha1, x, hx, rfl⟩ := Submodule.mem_sup.mp ha
  obtain ⟨u', hu', x', hx', rfl⟩ := Submodule.mem_sup.mp ha1
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨s', rfl⟩ := Submodule.mem_span_singleton.mp hx'
  simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, hw' u' hu', heU' u' hu', hfU' u' hu', hee, hff, hef, hfe]
  ring

variable {V : Type*} [AddCommGroup V] [Module F V]
variable (b c : V →ₗ[F] (ι → F)) (D : V →ₗ[F] Matrix ι ι F)

theorem Dop_add_left (z z' : V) (u : (ι → F) × (ι → F)) :
    Dop D (z + z') u = Dop D z u + Dop D z' u := by
  simp [Dop, vecMul_add, add_mulVec]

theorem Dop_smul_left (s : F) (z : V) (u : (ι → F) × (ι → F)) :
    Dop D (s • z) u = s • Dop D z u := by
  simp [Dop, vecMul_smul, smul_mulVec]

/-- The bilinear form `(z, y) ↦ ⟨𝒟_z Φ(y), g⟩`. -/
def pairBil (g : (ι → F) × (ι → F)) : V →ₗ[F] V →ₗ[F] F :=
  LinearMap.mk₂ F (fun z y => hypB (Dop D z (Φ b c y)) g)
    (by intro z z' y; simp [Dop_add_left])
    (by intro s z y; simp [Dop_smul_left])
    (by intro z y y'; simp)
    (by intro s z y; simp)

theorem pairBil_apply (g : (ι → F) × (ι → F)) (z y : V) :
    pairBil b c D g z y = hypB (Dop D z (Φ b c y)) g := rfl

/-- **Lemma B2.**  In the Lagrangian and in the codimension-one case there is a bilinear form
`lam` such that `lam z y = 0` forces `𝒟_z Φ(y) ∈ U`, for all `z` in the endpoint kernel. -/
theorem exists_lam [FiniteDimensional F V] (hQ0 : ∀ y, b y ⬝ᵥ c y = 0)
    (hQ1 : ∀ y, tri (b y) (D y) (c y) = 0) (hQ2 : ∀ y, tri (b y) (D y ^ 2) (c y) = 0)
    (h2 : (2 : F) ≠ 0)
    (hdim : Fintype.card ι + finrank F (LinearMap.ker b ⊓ LinearMap.ker c : Submodule F V)
      ≤ finrank F V + 1) :
    ∃ lam : V →ₗ[F] V →ₗ[F] F, ∀ z, b z = 0 → c z = 0 → ∀ y, lam z y = 0 →
      ∃ w, b w = b y ᵥ* D z ∧ c w = D z *ᵥ c y := by
  have hΦ : ∀ x : V, Φ b c x = (b x, c x) := fun _ => rfl
  have r1 := LinearMap.finrank_range_add_finrank_ker (Φ b c)
  have r2 : LinearMap.ker (Φ b c) = LinearMap.ker b ⊓ LinearMap.ker c := LinearMap.ker_prod b c
  rw [r2] at r1
  have hisoU : ∀ u ∈ LinearMap.range (Φ b c), ∀ v ∈ LinearMap.range (Φ b c), hypB u v = 0 := by
    rintro _ ⟨y, rfl⟩ _ ⟨y', rfl⟩
    exact pol0 b c hQ0 y y'
  have r5 := finrank_le_of_isotropic _ hisoU
  by_cases hLag : finrank F V
      = Fintype.card ι + finrank F (LinearMap.ker b ⊓ LinearMap.ker c : Submodule F V)
  · exact ⟨0, fun z hbz hcz y _ => lagrangian_exists b c D hQ0 hQ1 hQ2 h2 hbz hcz hLag y⟩
  have hcodim : finrank F (LinearMap.range (Φ b c)) + 1 = Fintype.card ι := by omega
  obtain ⟨e, f, heU, hfU, hee, hff, hef, hdec⟩ := hyperbolic_pair h2 _ hisoU hcodim
  have hfe : hypB f e = 1 := by rw [hypB_comm]; exact hef
  have heU' := mem_orth.mp heU
  have hfU' := mem_orth.mp hfU
  -- 𝒟_z Φ(y) lies in U^⊥, and these vectors are pairwise orthogonal for fixed z
  have hx_orth : ∀ z, b z = 0 → c z = 0 → ∀ y,
      Dop D z (Φ b c y) ∈ orth (LinearMap.range (Φ b c)) := by
    intro z hbz hcz y
    rw [mem_orth]
    rintro _ ⟨y', rfl⟩
    have := hyp_pow b c D z 1 0 y y'
    simp only [pow_one, pow_zero, Module.End.one_apply, add_zero] at this
    rw [this]
    exact pol1 b c D hQ1 hbz hcz y y'
  have hxx : ∀ z, b z = 0 → c z = 0 → ∀ y y',
      hypB (Dop D z (Φ b c y)) (Dop D z (Φ b c y')) = 0 := by
    intro z hbz hcz y y'
    have := hyp_pow b c D z 1 1 y y'
    simp only [pow_one, Nat.reduceAdd] at this
    rw [this]
    exact pol2 b c D hQ2 hbz hcz h2 y y'
  -- the two coordinates
  have hprod : ∀ z, b z = 0 → c z = 0 → ∀ y y',
      hypB (Dop D z (Φ b c y)) f * hypB (Dop D z (Φ b c y')) e
        + hypB (Dop D z (Φ b c y')) f * hypB (Dop D z (Φ b c y)) e = 0 := by
    intro z hbz hcz y y'
    set x := Dop D z (Φ b c y) with hx
    set x' := Dop D z (Φ b c y') with hx'
    have hu := hdec x (hx_orth z hbz hcz y)
    have hu' := hdec x' (hx_orth z hbz hcz y')
    set u := x - hypB x f • e - hypB x e • f with hudef
    set u' := x' - hypB x' f • e - hypB x' e • f with hu'def
    have ex : x = u + hypB x f • e + hypB x e • f := by rw [hudef]; abel
    have ex' : x' = u' + hypB x' f • e + hypB x' e • f := by rw [hu'def]; abel
    have h0 := hxx z hbz hcz y y'
    rw [← hx, ← hx'] at h0
    have key : hypB (u + hypB x f • e + hypB x e • f) (u' + hypB x' f • e + hypB x' e • f)
        = hypB x f * hypB x' e + hypB x' f * hypB x e := by
      have a1 := hisoU u hu u' hu'
      have a2 : hypB u e = 0 := by rw [hypB_comm]; exact heU' u hu
      have a3 : hypB u f = 0 := by rw [hypB_comm]; exact hfU' u hu
      have a4 := heU' u' hu'
      have a5 := hfU' u' hu'
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        a1, a2, a3, a4, a5, hee, hff, hef, hfe]
      ring
    rw [← ex, ← ex', h0] at key
    exact key.symm
  have hdich : ∀ z, b z = 0 → c z = 0 →
      (∀ y, hypB (Dop D z (Φ b c y)) f = 0) ∨ (∀ y, hypB (Dop D z (Φ b c y)) e = 0) := by
    intro z hbz hcz
    by_contra hno
    push Not at hno
    obtain ⟨⟨y1, h1⟩, ⟨y2, h2'⟩⟩ := hno
    have s1 := hprod z hbz hcz y1 y1
    have s2 := hprod z hbz hcz y2 y2
    have s12 := hprod z hbz hcz y1 y2
    have e1 : hypB (Dop D z (Φ b c y1)) e = 0 := by
      have : (2 : F) * (hypB (Dop D z (Φ b c y1)) f * hypB (Dop D z (Φ b c y1)) e) = 0 := by
        linear_combination s1
      exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2)).resolve_left h1
    have e2 : hypB (Dop D z (Φ b c y2)) f = 0 := by
      have : (2 : F) * (hypB (Dop D z (Φ b c y2)) f * hypB (Dop D z (Φ b c y2)) e) = 0 := by
        linear_combination s2
      exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2)).resolve_right h2'
    rw [e1, e2] at s12
    simp only [mul_zero, zero_mul, add_zero] at s12
    exact (mul_eq_zero.mp s12).elim h1 h2'
  have hglob : (∀ z, b z = 0 → c z = 0 → ∀ y, hypB (Dop D z (Φ b c y)) f = 0) ∨
      (∀ z, b z = 0 → c z = 0 → ∀ y, hypB (Dop D z (Φ b c y)) e = 0) := by
    by_contra hno
    push Not at hno
    obtain ⟨⟨z1, hb1, hc1, y1, h1⟩, ⟨z2, hb2, hc2, y2, h2'⟩⟩ := hno
    have d1 : ∀ y, hypB (Dop D z1 (Φ b c y)) e = 0 :=
      (hdich z1 hb1 hc1).resolve_left (fun h => h1 (h y1))
    have d2 : ∀ y, hypB (Dop D z2 (Φ b c y)) f = 0 :=
      (hdich z2 hb2 hc2).resolve_right (fun h => h2' (h y2))
    have hb12 : b (z1 + z2) = 0 := by rw [map_add, hb1, hb2, add_zero]
    have hc12 : c (z1 + z2) = 0 := by rw [map_add, hc1, hc2, add_zero]
    rcases hdich (z1 + z2) hb12 hc12 with h | h
    · have := h y1
      rw [Dop_add_left, map_add, LinearMap.add_apply, d2 y1, add_zero] at this
      exact h1 this
    · have := h y2
      rw [Dop_add_left, map_add, LinearMap.add_apply, d1 y2, zero_add] at this
      exact h2' this
  have hfinal : ∀ z, b z = 0 → c z = 0 → ∀ y, hypB (Dop D z (Φ b c y)) f = 0 →
      hypB (Dop D z (Φ b c y)) e = 0 → ∃ w, b w = b y ᵥ* D z ∧ c w = D z *ᵥ c y := by
    intro z hbz hcz y hf0 he0
    have hmem := hdec _ (hx_orth z hbz hcz y)
    rw [hf0, he0, zero_smul, zero_smul, sub_zero, sub_zero] at hmem
    obtain ⟨w, hw⟩ := hmem
    exact ⟨w, congrArg Prod.fst hw, congrArg Prod.snd hw⟩
  rcases hglob with hg | hg
  · exact ⟨pairBil b c D e, fun z hbz hcz y hl =>
      hfinal z hbz hcz y (hg z hbz hcz y) hl⟩
  · exact ⟨pairBil b c D f, fun z hbz hcz y hl =>
      hfinal z hbz hcz y hl (hg z hbz hcz y)⟩

end PermN
