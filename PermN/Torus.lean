/-
Elementary torus degeneration: properties of a subspace `K` of matrices pass to the
coordinate subspace spanned by the leading cells ("pivots") of `K`.
-/
import PermN.Cubic

open Matrix Finset Polynomial

namespace PermN

variable {n : ℕ} {F : Type*} [Field F]

open Classical in
/-- The set of leading cells (w.r.t. the weight order) of vectors of `K`. -/
noncomputable def pivots (K : Submodule F (Mn n F)) : Finset (Cell n) :=
  Finset.univ.filter fun p =>
    ∃ v ∈ K, v p.1 p.2 = 1 ∧ ∀ q : Cell n, wt q < wt p → v q.1 q.2 = 0

theorem mem_pivots {K : Submodule F (Mn n F)} {p : Cell n} :
    p ∈ pivots K ↔ ∃ v ∈ K, v p.1 p.2 = 1 ∧ ∀ q : Cell n, wt q < wt p → v q.1 q.2 = 0 := by
  classical
  simp [pivots]

/-- There are at least `dim K` pivots. -/
theorem finrank_le_card_pivots (K : Submodule F (Mn n F)) :
    Module.finrank F K ≤ (pivots K).card := by
  classical
  let L : K →ₗ[F] (pivots K → F) :=
    { toFun := fun v p => (v : Mn n F) p.1.1 p.1.2
      map_add' := fun v w => by funext p; simp
      map_smul' := fun s v => by funext p; simp }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hne
    have hex : ∃ q : Cell n, (v : Mn n F) q.1 q.2 ≠ 0 := by
      by_contra h
      push Not at h
      apply hne
      ext i j
      exact h (i, j)
    obtain ⟨q0, hq0⟩ := hex
    obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image
      (univ.filter fun q : Cell n => (v : Mn n F) q.1 q.2 ≠ 0) wt ⟨q0, by simp [hq0]⟩
    have hpv : (v : Mn n F) p.1 p.2 ≠ 0 := by simpa using hp
    have hpiv : p ∈ pivots K := by
      rw [mem_pivots]
      refine ⟨((v : Mn n F) p.1 p.2)⁻¹ • (v : Mn n F), K.smul_mem _ v.2, by simp [hpv], ?_⟩
      intro q hq
      have : (v : Mn n F) q.1 q.2 = 0 := by
        by_contra h
        exact absurd (hmin q (by simp [h])) (not_le.mpr hq)
      simp [this]
    have := congrFun hv ⟨p, hpiv⟩
    exact hpv this
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using h

theorem exists_pivot_vectors (K : Submodule F (Mn n F)) :
    ∃ v : Cell n → Mn n F, (∀ p ∈ pivots K, v p ∈ K) ∧ (∀ p ∈ pivots K, v p p.1 p.2 = 1) ∧
      ∀ p ∈ pivots K, ∀ q : Cell n, wt q < wt p → v p q.1 q.2 = 0 := by
  classical
  have hv : ∀ p ∈ pivots K, ∃ v ∈ K, v p.1 p.2 = 1 ∧
      ∀ q : Cell n, wt q < wt p → v q.1 q.2 = 0 := fun p hp => mem_pivots.1 hp
  choose! v hvK hv1 hv0 using hv
  exact ⟨v, hvK, hv1, hv0⟩

section curve

variable (K : Submodule F (Mn n F)) (c : Cell n → F) (v : Cell n → Mn n F)

/-- The polynomial curve through `∑ c_p E_p` whose points at `t ≠ 0` lie in `τ_t K`. -/
noncomputable def Zp : Cell n → F[X] := fun q => ∑ p ∈ pivots K,
  C (c p * v p q.1 q.2) * (if wt p ≤ wt q then X ^ (wt q - wt p) else 0)

/-- The element of `K` with `τ_t (kvec t) = Z(t)`. -/
noncomputable def kvec (t : F) : Mn n F := ∑ p ∈ pivots K, (c p * (t⁻¹) ^ wt p) • v p

variable {K c v}

theorem kvec_mem (hvK : ∀ p ∈ pivots K, v p ∈ K) (t : F) : kvec K c v t ∈ K :=
  K.sum_mem fun p hp => K.smul_mem _ (hvK p hp)

theorem Zp_eval_ne (hv0 : ∀ p ∈ pivots K, ∀ q : Cell n, wt q < wt p → v p q.1 q.2 = 0)
    {t : F} (ht : t ≠ 0) :
    (Matrix.of fun i j => (Zp K c v (i, j)).eval t) = τ t (kvec K c v t) := by
  ext i j
  simp only [Matrix.of_apply, τ_apply, Zp, kvec, eval_finsetSum, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  by_cases hle : wt p ≤ wt (i, j)
  · simp only [hle, ↓reduceIte, eval_mul, eval_C, eval_pow, eval_X]
    have : t ^ wt (i, j) = t ^ (wt (i, j) - wt p) * t ^ wt p := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [this, inv_pow]
    field_simp
  · have := hv0 p hp (i, j) (not_le.mp hle)
    simp [hle, this]

theorem Zp_eval_zero (hv1 : ∀ p ∈ pivots K, v p p.1 p.2 = 1) :
    (Matrix.of fun i j => (Zp K c v (i, j)).eval 0) = ∑ p ∈ pivots K, c p • E p := by
  ext i j
  simp only [Matrix.of_apply, Zp, eval_finsetSum, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, E_apply]
  refine Finset.sum_congr rfl fun p hp => ?_
  by_cases hpq : p = (i, j)
  · subst hpq
    simp [hv1 _ hp]
  · have hne : wt p ≠ wt (i, j) := fun h => hpq (wt_injective h)
    have hcond : ¬(p.1 = i ∧ p.2 = j) := fun h => hpq (Prod.ext h.1 h.2)
    simp only [hcond, ↓reduceIte, mul_zero]
    by_cases hle : wt p ≤ wt (i, j)
    · have : wt (i, j) - wt p ≠ 0 := by omega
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

/-- **Torus degeneration** for weighted-homogeneous polynomial functions. -/
theorem torus [Infinite F] (K : Submodule F (Mn n F)) {f : Mn n F → F} {a b : ℕ}
    (hpoly : f ∈ polyAlg n F) (hhom : Hom a b f) (hK : ∀ z ∈ K, f z = 0) (c : Cell n → F) :
    f (∑ p ∈ pivots K, c p • E p) = 0 := by
  obtain ⟨v, hvK, hv1, hv0⟩ := exists_pivot_vectors K
  obtain ⟨G, hG⟩ := exists_poly_of_mem hpoly (Zp K c v)
  have h0 := eval_zero_of_forall_ne G (fun t ht => by
    rw [hG, Zp_eval_ne hv0 ht]
    have := hhom t (kvec K c v t)
    rw [hK _ (kvec_mem hvK t), mul_zero] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ ht))
  rw [hG, Zp_eval_zero hv1] at h0
  exact h0

theorem τ_τ_inv {t : F} (ht : t ≠ 0) (Y : Mn n F) : τ t (τ t⁻¹ Y) = Y := by
  ext i j
  simp only [τ_apply, inv_pow]
  field_simp

/-- Limit of a family of hyperplanes on which the cubic coefficient vanishes. -/
theorem hyperplane_limit [Infinite F] (A Zc : Cell n → F[X])
    (hstar : ∀ t : F, t ≠ 0 → ∀ Y : Mn n F, (∑ q : Cell n, (A q).eval t * Y q.1 q.2 = 0) →
      c3 (Matrix.of fun i j => (Zc (i, j)).eval t) Y = 0) :
    ∃ ℓ : Mn n F →ₗ[F] F, ∀ y, ℓ y = 0 → c3 (Matrix.of fun i j => (Zc (i, j)).eval 0) y = 0 := by
  classical
  by_cases hA0 : ∀ q, A q = 0
  · refine ⟨0, fun y _ => ?_⟩
    have e : ∀ t : F, (c3 (Matrix.of fun i j => Zc (i, j)) (Matrix.of fun i j => C (y i j))).eval t
        = c3 (Matrix.of fun i j => (Zc (i, j)).eval t) y := fun t => by
      have h := c3_eval Zc (fun q => C (y q.1 q.2)) t
      simp only [eval_C] at h
      exact h
    have h := eval_zero_of_forall_ne
      (c3 (Matrix.of fun i j => Zc (i, j)) (Matrix.of fun i j => C (y i j))) (fun t ht => by
        rw [e]
        exact hstar t ht y (by simp [hA0]))
    rw [e] at h
    exact h
  · push Not at hA0
    have hex : ∃ k, ∃ q, (A q).coeff k ≠ 0 := by
      obtain ⟨q, hq⟩ := hA0
      by_contra hno
      push Not at hno
      exact hq (Polynomial.ext fun k => by simpa using hno k q)
    let k := Nat.find hex
    obtain ⟨q0, hq0⟩ := Nat.find_spec hex
    have hmin : ∀ d, d < k → ∀ q, (A q).coeff d = 0 := by
      intro d hd q
      by_contra hne
      exact Nat.find_min hex hd ⟨q, hne⟩
    have hdiv : ∀ q, (X : F[X]) ^ k ∣ A q := fun q =>
      Polynomial.X_pow_dvd_iff.mpr fun d hd => hmin d hd q
    choose B hB using hdiv
    have hα0 : (B q0).eval 0 ≠ 0 := by
      have : (A q0).coeff k = (B q0).coeff 0 := by
        rw [hB q0, coeff_X_pow_mul']
        simp
      rw [← coeff_zero_eq_eval_zero, ← this]
      exact hq0
    let ℓ : Mn n F →ₗ[F] F :=
      { toFun := fun y => ∑ q : Cell n, (B q).eval 0 * y q.1 q.2
        map_add' := fun y y' => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun s y => by
          simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          ring }
    refine ⟨ℓ, fun y hy => ?_⟩
    have hy' : ∑ q : Cell n, (B q).eval 0 * y q.1 q.2 = 0 := hy
    let T : F[X] := ∑ r : Cell n, C (((B q0).eval 0)⁻¹ * y r.1 r.2) * B r
    let Yc : Cell n → F[X] := fun q =>
      C (((B q0).eval 0)⁻¹ * y q.1 q.2) * B q0 - (if q = q0 then T else 0)
    have hsum : ∑ q : Cell n, B q * Yc q = 0 := by
      simp only [Yc, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [sub_eq_zero]
      simp only [T, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      ring
    have hT0 : T.eval 0 = 0 := by
      simp only [T, eval_finsetSum, eval_mul, eval_C]
      have : ∑ r : Cell n, ((B q0).eval 0)⁻¹ * y r.1 r.2 * (B r).eval 0
          = ((B q0).eval 0)⁻¹ * ∑ r : Cell n, (B r).eval 0 * y r.1 r.2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        ring
      rw [this, hy', mul_zero]
    have hY0 : (Matrix.of fun i j => (Yc (i, j)).eval 0) = y := by
      ext i j
      simp only [Matrix.of_apply, Yc, eval_sub, eval_mul, eval_C]
      by_cases hq : (i, j) = q0
      · subst hq
        simp only [if_true, hT0, sub_zero]
        field_simp
      · simp only [hq, if_false, eval_zero, sub_zero]
        field_simp
    have h := eval_zero_of_forall_ne
      (c3 (Matrix.of fun i j => Zc (i, j)) (Matrix.of fun i j => Yc (i, j))) (fun t ht => by
        rw [c3_eval]
        apply hstar t ht
        have : ∑ q : Cell n, (A q).eval t * (Yc q).eval t
            = (X ^ k * ∑ q : Cell n, B q * Yc q).eval t := by
          rw [Finset.mul_sum, eval_finsetSum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← mul_assoc, ← hB q, eval_mul]
        simpa [hsum] using this)
    rw [c3_eval, hY0] at h
    exact h

/-- **Torus degeneration of a hyperplane condition.**  If on `K` the cubic coefficient
`c3 z ·` vanishes on the kernel of a linear form depending linearly on `z`, then at each point
of the pivot subspace it vanishes on the kernel of some linear form. -/
theorem torus_hyperplane [Infinite F] (K : Submodule F (Mn n F))
    (lam : Mn n F →ₗ[F] Mn n F →ₗ[F] F) (hlam : ∀ z ∈ K, ∀ y, lam z y = 0 → c3 z y = 0)
    (c : Cell n → F) :
    ∃ ℓ : Mn n F →ₗ[F] F, ∀ y, ℓ y = 0 → c3 (∑ p ∈ pivots K, c p • E p) y = 0 := by
  obtain ⟨v, hvK, hv1, hv0⟩ := exists_pivot_vectors K
  let M := 2 * (n * n)
  let A : Cell n → F[X] := fun q =>
    ∑ p ∈ pivots K, C (c p * lam (v p) (E q)) * X ^ (M - wt p - wt q)
  have hA : ∀ t : F, t ≠ 0 → ∀ Y : Mn n F,
      ∑ q : Cell n, (A q).eval t * Y q.1 q.2 = t ^ M * lam (kvec K c v t) (τ t⁻¹ Y) := by
    intro t ht Y
    rw [lin_eq_sum (lam (kvec K c v t)), ← Fintype.sum_prod_type', Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [A, kvec, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, map_sum, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, τ_apply, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hle : wt p + wt q ≤ M := by
      have h1 := wt_lt p
      have h2 := wt_lt q
      omega
    have hpow : t ^ M = t ^ (M - wt p - wt q) * t ^ wt p * t ^ wt q := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    rw [hpow, inv_pow, inv_pow]
    field_simp
  obtain ⟨ℓ, hℓ⟩ := hyperplane_limit A (Zp K c v) (fun t ht Y hY => by
    rw [hA t ht Y] at hY
    have h1 : lam (kvec K c v t) (τ t⁻¹ Y) = 0 :=
      (mul_eq_zero.mp hY).resolve_left (pow_ne_zero _ ht)
    have h2 := hlam _ (kvec_mem hvK t) _ h1
    have h3 := c3_τ t (kvec K c v t) (τ t⁻¹ Y)
    rw [h2, mul_zero, τ_τ_inv ht] at h3
    rw [Zp_eval_ne hv0 ht]
    exact h3)
  refine ⟨ℓ, fun y hy => ?_⟩
  have := hℓ y hy
  rw [Zp_eval_zero hv1] at this
  exact this

end PermN
