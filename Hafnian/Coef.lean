/-
Properties of the coefficients `coefH k R z y`: polynomial dependence, behaviour under the
torus with the weights `2 ^ u + 2 ^ v`, and transport of perfect matchings along an order
embedding of the vertices.
-/
import Hafnian.Matching

open Finset Polynomial PermN

noncomputable section

namespace Hafnian

variable {m : ℕ} {F : Type*} [Field F]

theorem coefH_eval (k : ℕ) (R : Finset (Fin m)) (Z Y : Edge m → F[X]) (t : F) :
    (coefH k R Z Y).eval t = coefH k R (fun e => (Z e).eval t) (fun e => (Y e).eval t) := by
  simp only [coefH, eval_finsetSum, eval_mul, eval_prod]

theorem coefH_torus (k : ℕ) (R : Finset (Fin m)) (φ : Fin m → ℕ) (t : F) (z y : Edge m → F) :
    coefH k R (fun e => t ^ wE φ e * z e) (fun e => t ^ wE φ e * y e)
      = t ^ (∑ v ∈ R, φ v) * coefH k R z y := by
  rw [coefH, coefH, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun B hB => ?_
  have hBA : B ⊆ A := (Finset.mem_powersetCard.mp hB).1
  have hs : ∑ e ∈ B, wE φ e + ∑ e ∈ A \ B, wE φ e = ∑ v ∈ R, φ v := by
    rw [add_comm, Finset.sum_sdiff hBA, (mem_PMs.mp hA).sum_wE]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum, ← hs, pow_add]
  ring

theorem coefH_smul_right (k : ℕ) (R : Finset (Fin m)) (a : F) (z y : Edge m → F) :
    coefH k R z (a • y) = a ^ k * coefH k R z y := by
  rw [coefH, coefH, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun B hB => ?_
  have hk := (Finset.mem_powersetCard.mp hB).2
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, hk]
  ring

theorem coefH_mem (k : ℕ) (R : Finset (Fin m)) (y : Edge m → F) :
    (fun z => coefH k R z y) ∈ Gen.polyAlg (Edge m) F := by
  have : (fun z => coefH k R z y) = ∑ A ∈ PMs R, ∑ B ∈ A.powersetCard k,
      algebraMap F ((Edge m → F) → F) (∏ e ∈ B, y e) * ∏ e ∈ A \ B, Gen.coord e := by
    funext z
    simp [coefH, Gen.coord, Finset.sum_apply, Finset.prod_apply]
  rw [this]
  exact sum_mem fun A _ => sum_mem fun B _ =>
    mul_mem (Subalgebra.algebraMap_mem _ _) (prod_mem fun e _ => Gen.coord_mem e)

theorem hafOn_mem (R : Finset (Fin m)) :
    (hafOn R : (Edge m → F) → F) ∈ Gen.polyAlg (Edge m) F := by
  have : (hafOn R : (Edge m → F) → F) = ∑ A ∈ PMs R, ∏ e ∈ A, Gen.coord e := by
    funext z
    simp [hafOn, Gen.coord, Finset.sum_apply, Finset.prod_apply]
  rw [this]
  exact sum_mem fun A _ => prod_mem fun e _ => Gen.coord_mem e

/-- The coefficient of `lam ^ 2` is bilinear on unit vectors. -/
theorem coefH_two_scaled (R : Finset (Fin m)) (z : Edge m → F) (e f : Edge m) (a b : F) :
    coefH 2 R z (a • (Gen.E e : Edge m → F) + b • (Gen.E f : Edge m → F))
      = a * b * coefH 2 R z ((Gen.E e : Edge m → F) + Gen.E f) := by
  rw [coefH, coefH, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun B hB => ?_
  obtain ⟨g1, g2, hne, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hB).2
  rw [Finset.prod_pair hne, Finset.prod_pair hne]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Gen.E_apply]
  split_ifs <;> first | (exfalso; subst_vars; exact hne rfl) | ring

/-- Coefficients of a polynomial that is divisible by `X ^ 2` as a function. -/
theorem poly_coeffs3 [Infinite F] (P : F[X]) (g0 g1 : F) (Rp : F[X])
    (h : ∀ lam : F, P.eval lam = lam ^ 2 * (g0 + lam * g1 + lam ^ 2 * Rp.eval lam)) :
    P.coeff 1 = 0 ∧ P.coeff 2 = g0 ∧ P.coeff 3 = g1 := by
  have hP : P = C g0 * X ^ 2 + C g1 * X ^ 3 + X ^ 4 * Rp := by
    apply Polynomial.funext
    intro lam
    rw [h]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    ring
  rw [hP]
  simp [coeff_X_pow_mul', coeff_C_mul, coeff_X_pow]

/-! ### Indicators and unit vectors -/

theorem E_eq_ind (e : Edge m) : (Gen.E e : Edge m → F) = ind {e} := by
  funext q
  simp [Gen.E_apply, ind]

theorem E_add_E {e f : Edge m} (hne : e ≠ f) :
    (Gen.E e : Edge m → F) + Gen.E f = ind {e, f} := by
  funext q
  by_cases h1 : q = e
  · subst h1
    simp [Gen.E_apply, ind, hne]
  · by_cases h2 : q = f
    · subst h2
      simp [Gen.E_apply, ind, h1]
    · simp [Gen.E_apply, ind, h1, h2]

theorem sum_ind {M T : Finset (Edge m)} (h : M ⊆ T) :
    ∑ p ∈ T, (ind M p : F) • (Gen.E p : Edge m → F) = ind M := by
  classical
  funext q
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Gen.E_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq]
  by_cases hq : q ∈ T
  · simp [hq]
  · have : q ∉ M := fun hM => hq (h hM)
    simp [hq, ind, this]

/-! ### Transport along an order embedding of the vertices -/

/-- The embedding of the edges for an order embedding of the vertices. -/
def edgeEmb {k : ℕ} (r : Fin k ↪o Fin m) : Edge k ↪ Edge m where
  toFun e := ⟨(r e.1.1, r e.1.2), r.lt_iff_lt.mpr e.2⟩
  inj' := by
    intro e f h
    have h1 := congrArg (fun x : Edge m => x.1.1) h
    have h2 := congrArg (fun x : Edge m => x.1.2) h
    exact Subtype.ext (Prod.ext (r.injective h1) (r.injective h2))

theorem mem_ends_edgeEmb {k : ℕ} (r : Fin k ↪o Fin m) (e : Edge k) (x : Fin k) :
    r x ∈ ends (edgeEmb r e) ↔ x ∈ ends e := by
  simp only [mem_ends, edgeEmb, Function.Embedding.coeFn_mk]
  constructor
  · rintro (h | h)
    · exact Or.inl (r.injective h)
    · exact Or.inr (r.injective h)
  · rintro (h | h)
    · exact Or.inl (congrArg r h)
    · exact Or.inr (congrArg r h)

theorem ends_edgeEmb_subset {k : ℕ} (r : Fin k ↪o Fin m) (e : Edge k) :
    ends (edgeEmb r e) ⊆ univ.map r.toEmbedding := by
  intro v hv
  rw [Finset.mem_map]
  rcases mem_ends.mp hv with h | h
  · exact ⟨e.1.1, Finset.mem_univ _, h.symm⟩
  · exact ⟨e.1.2, Finset.mem_univ _, h.symm⟩

/-- Perfect matchings of the image of an order embedding. -/
theorem isPM_map_iff {k : ℕ} (r : Fin k ↪o Fin m) (B : Finset (Edge k)) :
    IsPM (univ.map r.toEmbedding) (B.map (edgeEmb r)) ↔ IsPM univ B := by
  constructor
  · intro h
    refine ⟨fun e _ => Finset.subset_univ _, fun x _ => ?_⟩
    obtain ⟨e', ⟨he', hx⟩, huniq⟩ := h.2 (r x) (Finset.mem_map_of_mem _ (Finset.mem_univ x))
    obtain ⟨e, heB, rfl⟩ := Finset.mem_map.mp he'
    refine ⟨e, ⟨heB, (mem_ends_edgeEmb r e x).mp hx⟩, ?_⟩
    rintro f ⟨hfB, hxf⟩
    exact (edgeEmb r).injective
      (huniq _ ⟨Finset.mem_map_of_mem _ hfB, (mem_ends_edgeEmb r f x).mpr hxf⟩)
  · intro h
    refine ⟨fun e' he' => ?_, fun v hv => ?_⟩
    · obtain ⟨e, -, rfl⟩ := Finset.mem_map.mp he'
      exact ends_edgeEmb_subset r e
    · obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hv
      obtain ⟨e, ⟨heB, hx⟩, huniq⟩ := h.2 x (Finset.mem_univ x)
      refine ⟨edgeEmb r e, ⟨Finset.mem_map_of_mem _ heB, (mem_ends_edgeEmb r e x).mpr hx⟩, ?_⟩
      rintro f' ⟨hf', hxf⟩
      obtain ⟨f, hfB, rfl⟩ := Finset.mem_map.mp hf'
      rw [huniq f ⟨hfB, (mem_ends_edgeEmb r f x).mp hxf⟩]

end Hafnian
