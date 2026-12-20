/-
The Pfaffian as a signed sum over perfect matchings.

For a set `R` of vertices of the complete graph on `Fin m`, `pfOn R x` is the sum over the
perfect matchings `A` of `R` of `sgn A * ∏ e ∈ A, x e`, where `sgn A = (-1) ^ cr A` and `cr A`
is the number of crossing pairs of edges of `A` (`e₁ < f₁ < e₂ < f₂`).  The Pfaffian of a
skew-symmetric `2 n × 2 n` matrix with entries `x (i, j)` above the diagonal is `pfOn univ x`.

The main result of this file is the **expansion in one variable** `pfOn_expand`: for an edge
`e₀ = (a, b)` with both ends in `R`,
`pfOn R x = pfOn R (x with x e₀ = 0) + (-1) ^ N * x e₀ * pfOn (R \ {a, b}) x`,
where `N` is the number of vertices of `R \ {a, b}` strictly between `a` and `b`.
-/
import Hafnian.Coef

open Finset

noncomputable section

namespace Pfaffian

open Hafnian

variable {m : ℕ}

/-- The edges `e` and `f` cross: `e₁ < f₁ < e₂ < f₂`. -/
def Cross (e f : Edge m) : Prop := e.1.1 < f.1.1 ∧ f.1.1 < e.1.2 ∧ e.1.2 < f.1.2

instance : DecidableRel (Cross (m := m)) := fun e f => by unfold Cross; infer_instance

/-- The number of crossing pairs of a set of edges. -/
def cr (A : Finset (Edge m)) : ℕ := ∑ e ∈ A, ∑ f ∈ A, if Cross e f then 1 else 0

/-- The sign `(-1) ^ cr A`. -/
def sgn (A : Finset (Edge m)) : ℤ := (-1) ^ cr A

theorem not_cross_self (e : Edge m) : ¬ Cross e e := fun h => lt_irrefl _ h.1

theorem cr_insert {e₀ : Edge m} {A : Finset (Edge m)} (h : e₀ ∉ A) :
    cr (insert e₀ A) = cr A + ∑ f ∈ A, ((if Cross e₀ f then 1 else 0) +
      (if Cross f e₀ then 1 else 0)) := by
  rw [cr, Finset.sum_insert h, Finset.sum_insert h, if_neg (not_cross_self e₀), zero_add, cr]
  rw [Finset.sum_congr rfl (fun e _ => Finset.sum_insert h), Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  ring

/-- The number of vertices of `R` strictly between the ends of `e`. -/
def between (R : Finset (Fin m)) (e : Edge m) : ℕ :=
  (R.filter fun v => e.1.1 < v ∧ v < e.1.2).card

/-- **Parity of the crossings with a new edge.** -/
theorem cross_parity {R : Finset (Fin m)} {A : Finset (Edge m)} (hA : IsPM R A) (e₀ : Edge m)
    (h₀ : ∀ v ∈ ends e₀, v ∉ R) :
    (∑ f ∈ A, ((if Cross e₀ f then 1 else 0) + (if Cross f e₀ then 1 else 0))) % 2
      = between R e₀ % 2 := by
  classical
  have hsum : between R e₀ = ∑ f ∈ A, ∑ v ∈ ends f,
      (if e₀.1.1 < v ∧ v < e₀.1.2 then 1 else 0) := by
    rw [between, Finset.card_filter, ← hA.biUnion,
      Finset.sum_biUnion (fun e he f hf hne => hA.disjoint he hf hne)]
  have hf : ∀ f ∈ A, ((if Cross e₀ f then 1 else 0) + (if Cross f e₀ then 1 else 0)) % 2
      = (∑ v ∈ ends f, (if e₀.1.1 < v ∧ v < e₀.1.2 then 1 else 0)) % 2 := by
    intro f hfA
    have hfR : ends f ⊆ R := hA.1 f hfA
    have hu : f.1.1 ∉ ends e₀ := fun h => h₀ _ h (hfR (mem_ends.mpr (Or.inl rfl)))
    have hv : f.1.2 ∉ ends e₀ := fun h => h₀ _ h (hfR (mem_ends.mpr (Or.inr rfl)))
    rw [mem_ends, not_or] at hu hv
    rw [ends, Finset.sum_pair (ne_of_lt f.2)]
    have h1 : f.1.1 < f.1.2 := f.2
    have h2 : e₀.1.1 < e₀.1.2 := e₀.2
    obtain ⟨hu1, hu2⟩ := hu
    obtain ⟨hv1, hv2⟩ := hv
    have hu1' : f.1.1.val ≠ e₀.1.1.val := fun h => hu1 (Fin.ext h)
    have hu2' : f.1.1.val ≠ e₀.1.2.val := fun h => hu2 (Fin.ext h)
    have hv1' : f.1.2.val ≠ e₀.1.1.val := fun h => hv1 (Fin.ext h)
    have hv2' : f.1.2.val ≠ e₀.1.2.val := fun h => hv2 (Fin.ext h)
    rw [Fin.lt_def] at h1 h2
    simp only [Cross, Fin.lt_def]
    split_ifs <;> omega
  rw [hsum, Finset.sum_nat_mod, Finset.sum_congr rfl hf, ← Finset.sum_nat_mod]

theorem sgn_insert {R : Finset (Fin m)} {A : Finset (Edge m)} (hA : IsPM R A) (e₀ : Edge m)
    (h₀ : ∀ v ∈ ends e₀, v ∉ R) (he₀ : e₀ ∉ A) :
    sgn (insert e₀ A) = (-1) ^ between R e₀ * sgn A := by
  rw [sgn, sgn, cr_insert he₀, pow_add, mul_comm, neg_one_pow_eq_pow_mod_two (R := ℤ),
    cross_parity hA e₀ h₀, ← neg_one_pow_eq_pow_mod_two]

theorem sgn_eq_one_or (A : Finset (Edge m)) : sgn A = 1 ∨ sgn A = -1 := by
  rw [sgn]
  rcases Nat.even_or_odd (cr A) with h | h
  · exact Or.inl h.neg_one_pow
  · exact Or.inr h.neg_one_pow

theorem sgn_ne_zero (A : Finset (Edge m)) : sgn A ≠ 0 := by
  rcases sgn_eq_one_or A with h | h <;> rw [h] <;> norm_num

/-! ### Perfect matchings that contain a given edge -/

theorem isPM_erase {R : Finset (Fin m)} {A : Finset (Edge m)} (hA : IsPM R A) {e₀ : Edge m}
    (he₀ : e₀ ∈ A) : IsPM (R \ ends e₀) (A.erase e₀) := by
  classical
  constructor
  · intro e he v hv
    obtain ⟨hne, heA⟩ := Finset.mem_erase.mp he
    refine Finset.mem_sdiff.mpr ⟨hA.1 e heA hv, fun hv0 => ?_⟩
    exact Finset.disjoint_left.mp (hA.disjoint heA he₀ hne) hv hv0
  · intro v hv
    obtain ⟨hvR, hv0⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨e, ⟨heA, hve⟩, huniq⟩ := hA.2 v hvR
    have hne : e ≠ e₀ := fun h => hv0 (h ▸ hve)
    refine ⟨e, ⟨Finset.mem_erase.mpr ⟨hne, heA⟩, hve⟩, ?_⟩
    rintro f ⟨hf, hvf⟩
    exact huniq f ⟨(Finset.mem_erase.mp hf).2, hvf⟩

theorem not_mem_of_isPM_sdiff {R : Finset (Fin m)} {B : Finset (Edge m)} {e₀ : Edge m}
    (hB : IsPM (R \ ends e₀) B) : e₀ ∉ B := by
  intro h
  have := hB.1 e₀ h (mem_ends.mpr (Or.inl rfl))
  exact (Finset.mem_sdiff.mp this).2 (mem_ends.mpr (Or.inl rfl))

theorem isPM_insert {R : Finset (Fin m)} {B : Finset (Edge m)} {e₀ : Edge m}
    (h : ends e₀ ⊆ R) (hB : IsPM (R \ ends e₀) B) : IsPM R (insert e₀ B) := by
  classical
  constructor
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | heB
    · exact h
    · exact (hB.1 e heB).trans Finset.sdiff_subset
  · intro v hvR
    by_cases hv0 : v ∈ ends e₀
    · refine ⟨e₀, ⟨Finset.mem_insert_self _ _, hv0⟩, ?_⟩
      rintro f ⟨hf, hvf⟩
      rcases Finset.mem_insert.mp hf with rfl | hfB
      · rfl
      · exact absurd hv0 (Finset.mem_sdiff.mp (hB.1 f hfB hvf)).2
    · obtain ⟨e, ⟨heB, hve⟩, huniq⟩ := hB.2 v (Finset.mem_sdiff.mpr ⟨hvR, hv0⟩)
      refine ⟨e, ⟨Finset.mem_insert_of_mem heB, hve⟩, ?_⟩
      rintro f ⟨hf, hvf⟩
      rcases Finset.mem_insert.mp hf with rfl | hfB
      · exact absurd hvf hv0
      · exact huniq f ⟨hfB, hvf⟩

/-! ### The Pfaffian -/

section ring

variable {S : Type*} [CommRing S]

/-- The signed sum over the perfect matchings of `R`. -/
def pfOn (R : Finset (Fin m)) (x : Edge m → S) : S :=
  ∑ A ∈ PMs R, (sgn A : S) * ∏ e ∈ A, x e

/-- **The Pfaffian** of the skew-symmetric `2 n × 2 n` matrix with entries `x` above the
diagonal. -/
def pf (n : ℕ) (x : Edge (2 * n) → S) : S := pfOn univ x

theorem pfOn_congr (R : Finset (Fin m)) {x y : Edge m → S}
    (h : ∀ e : Edge m, ends e ⊆ R → x e = y e) : pfOn R x = pfOn R y := by
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [Finset.prod_congr rfl fun e he => h e ((mem_PMs.mp hA).1 e he)]

theorem map_pfOn {T : Type*} [CommRing T] (φ : S →+* T) (R : Finset (Fin m)) (x : Edge m → S) :
    φ (pfOn R x) = pfOn R (fun e => φ (x e)) := by
  simp [pfOn, map_sum, map_prod]

theorem pfOn_empty (x : Edge m → S) : pfOn ∅ x = 1 := by
  classical
  have h : PMs (∅ : Finset (Fin m)) = {∅} := by
    ext A
    rw [mem_PMs, Finset.mem_singleton]
    constructor
    · intro hA
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      exact Finset.notMem_empty _ (hA.1 e he (mem_ends.mpr (Or.inl rfl)))
    · rintro rfl
      exact ⟨fun e he => absurd he (Finset.notMem_empty e), fun v hv =>
        absurd hv (Finset.notMem_empty v)⟩
  rw [pfOn, h, Finset.sum_singleton, sgn, cr]
  simp

theorem pfOn_torus (R : Finset (Fin m)) (φ : Fin m → ℕ) (t : S) (x : Edge m → S) :
    pfOn R (fun e => t ^ wE φ e * x e) = t ^ (∑ v ∈ R, φ v) * pfOn R x := by
  rw [pfOn, pfOn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, (mem_PMs.mp hA).sum_wE]
  ring

theorem pfOn_smul (R : Finset (Fin m)) (t : S) (x : Edge m → S) :
    pfOn R (t • x) = t ^ (R.card / 2) * pfOn R x := by
  rw [pfOn, pfOn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hc := (mem_PMs.mp hA).card
  have : A.card = R.card / 2 := by omega
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, this]
  ring

open Classical in
/-- The Pfaffian of the indicator of a set of at most `|R| / 2` edges. -/
theorem pfOn_ind (R : Finset (Fin m)) (B₀ : Finset (Edge m)) (hc : 2 * B₀.card ≤ R.card) :
    pfOn R (ind B₀ : Edge m → S) = if IsPM R B₀ then (sgn B₀ : S) else 0 := by
  have h1 : ∀ A ∈ PMs R, (sgn A : S) * ∏ e ∈ A, (ind B₀ : Edge m → S) e
      = if A = B₀ then (sgn B₀ : S) else 0 := by
    intro A hA
    simp only [ind, Finset.prod_boole]
    have hcA := (mem_PMs.mp hA).card
    by_cases hAB : A = B₀
    · subst hAB
      simp
    · rw [if_neg hAB, if_neg, mul_zero]
      intro hsub
      exact hAB (Finset.eq_of_subset_of_card_le hsub (by omega))
  rw [pfOn, Finset.sum_congr rfl h1, Finset.sum_ite_eq']
  simp [mem_PMs]

/-- **Expansion in one variable.** -/
theorem pfOn_expand (R : Finset (Fin m)) (e₀ : Edge m) (h : ends e₀ ⊆ R) (x : Edge m → S) :
    pfOn R x = pfOn R (Function.update x e₀ 0)
      + ((-1) ^ between (R \ ends e₀) e₀ : S) * x e₀ * pfOn (R \ ends e₀) x := by
  classical
  have hsplit : ∀ y : Edge m → S, pfOn R y
      = ∑ A ∈ (PMs R).filter (fun A => e₀ ∉ A), (sgn A : S) * ∏ e ∈ A, y e
        + ∑ A ∈ (PMs R).filter (fun A => e₀ ∈ A), (sgn A : S) * ∏ e ∈ A, y e := fun y => by
    rw [pfOn, add_comm, Finset.sum_filter_add_sum_filter_not]
  rw [hsplit x, hsplit (Function.update x e₀ 0)]
  have hA0 : ∑ A ∈ (PMs R).filter (fun A => e₀ ∉ A), (sgn A : S) * ∏ e ∈ A, x e
      = ∑ A ∈ (PMs R).filter (fun A => e₀ ∉ A),
          (sgn A : S) * ∏ e ∈ A, Function.update x e₀ 0 e := by
    refine Finset.sum_congr rfl fun A hA => ?_
    have h0 := (Finset.mem_filter.mp hA).2
    congr 1
    exact Finset.prod_congr rfl fun e he => (Function.update_of_ne
      (fun h' => h0 (by rw [← h']; exact he)) _ _).symm
  have hA1 : ∑ A ∈ (PMs R).filter (fun A => e₀ ∈ A),
      (sgn A : S) * ∏ e ∈ A, Function.update x e₀ 0 e = 0 := by
    refine Finset.sum_eq_zero fun A hA => ?_
    rw [Finset.prod_eq_zero (Finset.mem_filter.mp hA).2 (Function.update_self _ _ _), mul_zero]
  rw [hA0, hA1, add_zero, add_right_inj]
  -- the matchings that contain `e₀`
  have hR0 : ∀ v ∈ ends e₀, v ∉ R \ ends e₀ := fun v hv h' => (Finset.mem_sdiff.mp h').2 hv
  rw [pfOn, Finset.mul_sum]
  refine Finset.sum_bij' (fun A _ => A.erase e₀) (fun B _ => insert e₀ B) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    obtain ⟨hA1, he⟩ := Finset.mem_filter.mp hA
    exact mem_PMs.mpr (isPM_erase (mem_PMs.mp hA1) he)
  · intro B hB
    exact Finset.mem_filter.mpr ⟨mem_PMs.mpr (isPM_insert h (mem_PMs.mp hB)),
      Finset.mem_insert_self _ _⟩
  · intro A hA
    exact Finset.insert_erase (Finset.mem_filter.mp hA).2
  · intro B hB
    exact Finset.erase_insert (not_mem_of_isPM_sdiff (mem_PMs.mp hB))
  · intro A hA
    obtain ⟨hA1, he⟩ := Finset.mem_filter.mp hA
    have hB := isPM_erase (mem_PMs.mp hA1) he
    have hs := sgn_insert hB e₀ hR0 (Finset.notMem_erase e₀ A)
    rw [Finset.insert_erase he] at hs
    rw [hs, ← Finset.mul_prod_erase A x he]
    push_cast
    ring

/-- **The coefficient of `x e₀`**: along the line `x + lam • E e₀` the Pfaffian is affine,
with slope `± pfOn (R \ ends e₀) x`. -/
theorem pfOn_line (R : Finset (Fin m)) (e₀ : Edge m) (h : ends e₀ ⊆ R) (x : Edge m → S)
    (lam : S) :
    pfOn R (x + lam • Pi.single e₀ 1) = pfOn R x
      + lam * (((-1) ^ between (R \ ends e₀) e₀ : S) * pfOn (R \ ends e₀) x) := by
  classical
  have hy : Function.update (x + lam • Pi.single e₀ 1) e₀ 0 = Function.update x e₀ 0 := by
    funext e
    by_cases he : e = e₀
    · subst he; simp
    · simp [he]
  have hsub : pfOn (R \ ends e₀) (x + lam • Pi.single e₀ 1) = pfOn (R \ ends e₀) x := by
    refine pfOn_congr _ fun e he => ?_
    have hne : e ≠ e₀ := by
      rintro rfl
      have := he (mem_ends.mpr (Or.inl rfl))
      exact (Finset.mem_sdiff.mp this).2 (mem_ends.mpr (Or.inl rfl))
    simp [hne]
  rw [pfOn_expand R e₀ h, hy, hsub, pfOn_expand R e₀ h x]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  ring

end ring

end Pfaffian
