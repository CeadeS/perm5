/-
Torus degeneration for functions on a coordinate space `σ → F` with arbitrary injective
weights `w : σ → ℕ`.  This is the content of `PermN/Torus.lean` and of the torus part of
`PermN/Codim.lean`, without reference to matrices or to the permanent.
-/
import PermN.Limit

open Polynomial Module

noncomputable section

namespace PermN.Gen

variable {F : Type*} [Field F] {σ : Type*} [Fintype σ] [DecidableEq σ] (w : σ → ℕ)

/-- The torus action with weights `w`. -/
def τ (t : F) (z : σ → F) : σ → F := fun s => t ^ w s * z s

theorem τ_apply (t : F) (z : σ → F) (s : σ) : τ w t z s = t ^ w s * z s := rfl

/-- The unit vector of the coordinate `p`. -/
def E (p : σ) : σ → F := Pi.single p 1

theorem E_apply (p s : σ) : (E p : σ → F) s = if s = p then 1 else 0 := by
  simp [E, Pi.single_apply]

theorem τ_τ_inv {t : F} (ht : t ≠ 0) (y : σ → F) : τ w t (τ w t⁻¹ y) = y := by
  funext s
  simp only [τ_apply, inv_pow]
  field_simp

open Classical in
/-- The set of leading coordinates (for the weight order) of vectors of `K`. -/
def pivots (K : Submodule F (σ → F)) : Finset σ :=
  Finset.univ.filter fun p => ∃ v ∈ K, v p = 1 ∧ ∀ q : σ, w q < w p → v q = 0

theorem mem_pivots {K : Submodule F (σ → F)} {p : σ} :
    p ∈ pivots w K ↔ ∃ v ∈ K, v p = 1 ∧ ∀ q : σ, w q < w p → v q = 0 := by
  classical
  simp [pivots]

/-- `dim K` is at most the number of pivots. -/
theorem finrank_le_card_pivots (K : Submodule F (σ → F)) :
    finrank F K ≤ (pivots w K).card := by
  classical
  let L : K →ₗ[F] (pivots w K → F) :=
    { toFun := fun v p => (v : σ → F) p.1
      map_add' := fun v v' => by funext p; simp
      map_smul' := fun s v => by funext p; simp }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hne
    have hex : ∃ q : σ, (v : σ → F) q ≠ 0 := by
      by_contra h
      push Not at h
      apply hne
      apply Subtype.ext
      funext q
      exact h q
    obtain ⟨q0, hq0⟩ := hex
    obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter fun q : σ => (v : σ → F) q ≠ 0) w ⟨q0, by simp [hq0]⟩
    have hpv : (v : σ → F) p ≠ 0 := by simpa using hp
    have hpiv : p ∈ pivots w K := by
      rw [mem_pivots]
      refine ⟨((v : σ → F) p)⁻¹ • (v : σ → F), K.smul_mem _ v.2, by simp [hpv], ?_⟩
      intro q hq
      have : (v : σ → F) q = 0 := by
        by_contra h
        exact absurd (hmin q (by simp [h])) (not_le.mpr hq)
      simp [this]
    have := congrFun hv ⟨p, hpiv⟩
    exact hpv this
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using h

theorem exists_pivot_vectors (K : Submodule F (σ → F)) :
    ∃ v : σ → σ → F, (∀ p ∈ pivots w K, v p ∈ K) ∧ (∀ p ∈ pivots w K, v p p = 1) ∧
      ∀ p ∈ pivots w K, ∀ q : σ, w q < w p → v p q = 0 := by
  classical
  have hv : ∀ p ∈ pivots w K, ∃ v ∈ K, v p = 1 ∧ ∀ q : σ, w q < w p → v q = 0 :=
    fun p hp => (mem_pivots w).1 hp
  choose! v hvK hv1 hv0 using hv
  exact ⟨v, hvK, hv1, hv0⟩

section curve

variable (K : Submodule F (σ → F)) (c : σ → F) (v : σ → σ → F)

/-- The polynomial curve through `∑ c_p E_p` whose points at `t ≠ 0` lie in `τ_t K`. -/
def Zp : σ → F[X] := fun q => ∑ p ∈ pivots w K,
  C (c p * v p q) * (if w p ≤ w q then X ^ (w q - w p) else 0)

/-- The element of `K` with `τ_t (kvec t) = Z(t)`. -/
def kvec (t : F) : σ → F := ∑ p ∈ pivots w K, (c p * (t⁻¹) ^ w p) • v p

variable {K c v}

theorem kvec_mem (hvK : ∀ p ∈ pivots w K, v p ∈ K) (t : F) : kvec w K c v t ∈ K :=
  K.sum_mem fun p hp => K.smul_mem _ (hvK p hp)

theorem Zp_eval_ne (hv0 : ∀ p ∈ pivots w K, ∀ q : σ, w q < w p → v p q = 0)
    {t : F} (ht : t ≠ 0) :
    (fun s => (Zp w K c v s).eval t) = τ w t (kvec w K c v t) := by
  funext s
  simp only [τ_apply, Zp, kvec, eval_finsetSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  by_cases hle : w p ≤ w s
  · simp only [hle, ↓reduceIte, eval_mul, eval_C, eval_pow, eval_X]
    have : t ^ w s = t ^ (w s - w p) * t ^ w p := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [this, inv_pow]
    field_simp
  · have := hv0 p hp s (not_le.mp hle)
    simp [hle, this]

theorem Zp_eval_zero (hw : Function.Injective w) (hv1 : ∀ p ∈ pivots w K, v p p = 1) :
    (fun s => (Zp w K c v s).eval 0) = ∑ p ∈ pivots w K, c p • (E p : σ → F) := by
  funext s
  simp only [Zp, eval_finsetSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, E_apply]
  refine Finset.sum_congr rfl fun p hp => ?_
  by_cases hps : s = p
  · subst hps
    simp [hv1 _ hp]
  · have hne : w p ≠ w s := fun h => hps (hw h).symm
    simp only [hps, ↓reduceIte, mul_zero]
    by_cases hle : w p ≤ w s
    · have : w s - w p ≠ 0 := by omega
      simp [hle, this]
    · simp [hle]

end curve

theorem eval_zero_of_forall_ne [Infinite F] (G : F[X]) (h : ∀ t : F, t ≠ 0 → G.eval t = 0) :
    G.eval 0 = 0 := by
  have hG0 : G = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono (s := {t : F | t ≠ 0})
    · intro t ht; exact h t ht
    · exact (Set.finite_singleton (0 : F)).infinite_compl
  rw [hG0, eval_zero]

/-! ### Polynomial functions -/

/-- The coordinate function. -/
def coord (p : σ) : (σ → F) → F := fun z => z p

/-- The algebra of polynomial functions on `σ → F`. -/
def polyAlg (σ : Type*) (F : Type*) [Field F] : Subalgebra F ((σ → F) → F) :=
  Algebra.adjoin F (Set.range coord)

theorem coord_mem (p : σ) : (coord p : (σ → F) → F) ∈ polyAlg σ F :=
  Algebra.subset_adjoin ⟨p, rfl⟩

omit [Fintype σ] [DecidableEq σ] in
/-- Substituting one-variable polynomials into a polynomial function gives a polynomial. -/
theorem exists_poly_of_mem {f : (σ → F) → F} (hf : f ∈ polyAlg σ F) (Z : σ → F[X]) :
    ∃ G : F[X], ∀ t, G.eval t = f (fun s => (Z s).eval t) := by
  unfold polyAlg at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    exact ⟨Z p, fun t => rfl⟩
  | algebraMap r => exact ⟨Polynomial.C r, fun t => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨G, hG⟩ := hx
    obtain ⟨H, hH⟩ := hy
    exact ⟨G + H, fun t => by simp [hG, hH]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨G, hG⟩ := hx
    obtain ⟨H, hH⟩ := hy
    exact ⟨G * H, fun t => by simp [hG, hH]⟩

/-- Weighted homogeneity: `t^a f(τ_t z) = t^b f(z)`. -/
def Hom (a b : ℕ) (f : (σ → F) → F) : Prop :=
  ∀ (t : F) (z : σ → F), t ^ a * f (τ w t z) = t ^ b * f z

/-- **Torus degeneration** for weighted-homogeneous polynomial functions. -/
theorem torus [Infinite F] (hw : Function.Injective w) (K : Submodule F (σ → F))
    {f : (σ → F) → F} {a b : ℕ} (hpoly : f ∈ polyAlg σ F) (hhom : Hom w a b f)
    (hK : ∀ z ∈ K, f z = 0) (c : σ → F) :
    f (∑ p ∈ pivots w K, c p • (E p : σ → F)) = 0 := by
  obtain ⟨v, hvK, hv1, hv0⟩ := exists_pivot_vectors w K
  obtain ⟨G, hG⟩ := exists_poly_of_mem hpoly (Zp w K c v)
  have h0 := eval_zero_of_forall_ne G (fun t ht => by
    rw [hG, Zp_eval_ne w hv0 ht]
    have := hhom t (kvec w K c v t)
    rw [hK _ (kvec_mem w hvK t), mul_zero] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ ht))
  rw [hG, Zp_eval_zero w hw hv1] at h0
  exact h0

/-! ### Torus degeneration of a family of subspaces -/

theorem lin_eq_sum (ℓ : (σ → F) →ₗ[F] F) (y : σ → F) : ℓ y = ∑ s, y s * ℓ (E s) := by
  have hy : y = ∑ s, y s • (E s : σ → F) := by
    funext q
    simp [E_apply]
  conv_lhs => rw [hy]
  simp [map_sum]

/-- **Torus degeneration in codimension `c`.**  Let `L z` have rank at most `c` for `z ∈ K`,
and let `Cf z y` vanish on the kernel of `L z`, where `Cf` is polynomial and homogeneous for
the torus.  Then at each point of the pivot subspace there is a subspace of codimension at
most `c` on which `Cf` vanishes. -/
theorem torus_codim [Infinite F] (hw : Function.Injective w) (K : Submodule F (σ → F))
    {q : ℕ} (L : (σ → F) →ₗ[F] (σ → F) →ₗ[F] (Fin q → F)) (c : ℕ)
    (hrank : ∀ z ∈ K, finrank F (LinearMap.range (L z)) ≤ c)
    (Cf : (σ → F) → (σ → F) → F) {W : ℕ}
    (hCpoly : ∀ Z Y : σ → F[X], ∃ G : F[X], ∀ t,
      G.eval t = Cf (fun s => (Z s).eval t) (fun s => (Y s).eval t))
    (hChom : ∀ (t : F) (z y : σ → F), Cf (τ w t z) (τ w t y) = t ^ W * Cf z y)
    (hC : ∀ z ∈ K, ∀ y, L z y = 0 → Cf z y = 0) (coef : σ → F) :
    ∃ Y : Submodule F (σ → F), Fintype.card σ ≤ c + finrank F Y ∧ ∀ y ∈ Y,
      Cf (∑ p ∈ pivots w K, coef p • (E p : σ → F)) y = 0 := by
  obtain ⟨v, hvK, hv1, hv0⟩ := exists_pivot_vectors w K
  let Bw : ℕ := Finset.univ.sup w
  have hBw : ∀ s, w s ≤ Bw := fun s => Finset.le_sup (f := w) (Finset.mem_univ s)
  let M := 2 * Bw
  let A : Fin q → σ → F[X] := fun k s =>
    ∑ r ∈ pivots w K, C (coef r * L (v r) (E s) k) * X ^ (M - w r - w s)
  have hA : ∀ t : F, t ≠ 0 → ∀ y : σ → F,
      Amap A t y = t ^ M • L (kvec w K coef v t) (τ w t⁻¹ y) := by
    intro t ht y
    funext k
    have hlin := lin_eq_sum ((LinearMap.proj k).comp (L (kvec w K coef v t))) (τ w t⁻¹ y)
    simp only [LinearMap.comp_apply, LinearMap.proj_apply] at hlin
    simp only [Amap, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
    rw [hlin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [A, kvec, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, map_sum, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, τ_apply,
      Finset.sum_apply, Pi.smul_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hle : w r + w s ≤ M := by
      have h1 := hBw r
      have h2 := hBw s
      omega
    have hpow : t ^ M = t ^ (M - w r - w s) * t ^ w r * t ^ w s := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    rw [hpow, inv_pow, inv_pow]
    field_simp
  have hrk : ∀ t : F, t ≠ 0 → finrank F (LinearMap.range (Amap A t)) ≤ c := by
    intro t ht
    refine le_trans (Submodule.finrank_mono ?_)
      (hrank (kvec w K coef v t) (kvec_mem w hvK t))
    rintro _ ⟨y, rfl⟩
    rw [hA t ht y]
    exact Submodule.smul_mem _ _ ⟨_, rfl⟩
  obtain ⟨Y, hdim, hY⟩ := limit_kernel A c hrk
  refine ⟨Y, hdim, ?_⟩
  intro y hy
  obtain ⟨Yp, hYp0, hYpA⟩ := hY y hy
  have hY0 : (fun s => (Yp s).eval 0) = y := funext hYp0
  have hker : ∀ t : F, t ≠ 0 →
      L (kvec w K coef v t) (τ w t⁻¹ (fun s => (Yp s).eval t)) = 0 := by
    intro t ht
    have h1 : Amap A t (fun s => (Yp s).eval t) = 0 := by
      funext k
      have := congrArg (eval t) (hYpA k)
      simp only [eval_finsetSum, eval_mul, eval_zero] at this
      simpa [Amap] using this
    rw [hA t ht] at h1
    exact (smul_eq_zero.mp h1).resolve_left (pow_ne_zero _ ht)
  obtain ⟨G, hG⟩ := hCpoly (Zp w K coef v) Yp
  have h := eval_zero_of_forall_ne G (fun t ht => by
    rw [hG, Zp_eval_ne w hv0 ht]
    have h2 := hC _ (kvec_mem w hvK t) _ (hker t ht)
    have h3 := hChom t (kvec w K coef v t) (τ w t⁻¹ (fun s => (Yp s).eval t))
    rw [h2, mul_zero, τ_τ_inv w ht] at h3
    exact h3)
  rw [hG, hY0, Zp_eval_zero w hw hv1] at h
  exact h

end PermN.Gen
