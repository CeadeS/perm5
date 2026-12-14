/-
Elementary torus degeneration (Lemma 5): a weighted-homogeneous polynomial function
vanishing on a subspace `K` also vanishes on the coordinate subspace spanned by the
leading cells ("pivots") of `K`.
-/
import Perm5.Basic

open Matrix Finset

namespace Perm5

variable {F : Type*} [Field F]

open Classical in
/-- The set of leading cells (w.r.t. the weight order) of vectors of `K`. -/
noncomputable def pivots (K : Submodule F (M5 F)) : Finset Cell :=
  Finset.univ.filter fun p =>
    ∃ v ∈ K, v p.1 p.2 = 1 ∧ ∀ q : Cell, wt q < wt p → v q.1 q.2 = 0

theorem mem_pivots {K : Submodule F (M5 F)} {p : Cell} :
    p ∈ pivots K ↔ ∃ v ∈ K, v p.1 p.2 = 1 ∧ ∀ q : Cell, wt q < wt p → v q.1 q.2 = 0 := by
  classical
  simp [pivots]

/-- There are at least `dim K` pivots. -/
theorem finrank_le_card_pivots (K : Submodule F (M5 F)) :
    Module.finrank F K ≤ (pivots K).card := by
  classical
  let L : K →ₗ[F] (pivots K → F) :=
    { toFun := fun v p => (v : M5 F) p.1.1 p.1.2
      map_add' := fun v w => by funext p; simp
      map_smul' := fun s v => by funext p; simp }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hne
    have hex : ∃ q : Cell, (v : M5 F) q.1 q.2 ≠ 0 := by
      by_contra h
      push Not at h
      apply hne
      ext i j
      exact h (i, j)
    obtain ⟨q0, hq0⟩ := hex
    obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image
      (univ.filter fun q : Cell => (v : M5 F) q.1 q.2 ≠ 0) wt ⟨q0, by simp [hq0]⟩
    have hpv : (v : M5 F) p.1 p.2 ≠ 0 := by simpa using hp
    have hpiv : p ∈ pivots K := by
      rw [mem_pivots]
      refine ⟨((v : M5 F) p.1 p.2)⁻¹ • (v : M5 F), K.smul_mem _ v.2, by simp [hpv], ?_⟩
      intro q hq
      have : (v : M5 F) q.1 q.2 = 0 := by
        by_contra h
        exact absurd (hmin q (by simp [h])) (not_le.mpr hq)
      simp [this]
    have := congrFun hv ⟨p, hpiv⟩
    exact hpv this
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using h

/-- **Torus degeneration.** -/
theorem torus [Infinite F] (K : Submodule F (M5 F)) {f : M5 F → F} {a b : ℕ}
    (hpoly : f ∈ polyAlg F) (hhom : Hom a b f) (hK : ∀ z ∈ K, f z = 0) (c : Cell → F) :
    f (∑ p ∈ pivots K, c p • E p) = 0 := by
  classical
  have hv : ∀ p ∈ pivots K, ∃ v ∈ K, v p.1 p.2 = 1 ∧
      ∀ q : Cell, wt q < wt p → v q.1 q.2 = 0 := fun p hp => mem_pivots.1 hp
  choose! v hvK hv1 hv0 using hv
  let Zp : Cell → Polynomial F := fun q => ∑ p ∈ pivots K,
    Polynomial.C (c p * v p q.1 q.2) *
      (if wt p ≤ wt q then Polynomial.X ^ (wt q - wt p) else 0)
  obtain ⟨G, hG⟩ := exists_poly_of_mem hpoly Zp
  have hroot : ∀ t : F, t ≠ 0 → G.eval t = 0 := by
    intro t ht
    rw [hG]
    have hmat : (Matrix.of fun i j => (Zp (i, j)).eval t)
        = τ t (∑ p ∈ pivots K, (c p * (t⁻¹) ^ wt p) • v p) := by
      ext i j
      simp only [Matrix.of_apply, τ_apply, Zp, Polynomial.eval_finsetSum, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      by_cases hle : wt p ≤ wt (i, j)
      · simp only [hle, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X]
        have : t ^ wt (i, j) = t ^ (wt (i, j) - wt p) * t ^ wt p := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        rw [this, inv_pow]
        field_simp
      · have := hv0 p hp (i, j) (not_le.mp hle)
        simp [hle, this]
    rw [hmat]
    have hk : (∑ p ∈ pivots K, (c p * (t⁻¹) ^ wt p) • v p) ∈ K :=
      K.sum_mem fun p hp => K.smul_mem _ (hvK p hp)
    have := hhom t (∑ p ∈ pivots K, (c p * (t⁻¹) ^ wt p) • v p)
    rw [hK _ hk, mul_zero] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ ht)
  have hG0 : G = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono (s := {t : F | t ≠ 0})
    · intro t ht; exact hroot t ht
    · exact (Set.finite_singleton (0 : F)).infinite_compl
  have h0 := hG 0
  rw [hG0, Polynomial.eval_zero] at h0
  have hmat0 : (Matrix.of fun i j => (Zp (i, j)).eval 0) = ∑ p ∈ pivots K, c p • E p := by
    ext i j
    simp only [Matrix.of_apply, Zp, Polynomial.eval_finsetSum, Matrix.sum_apply,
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
  rw [← hmat0]
  exact h0.symm

end Perm5
