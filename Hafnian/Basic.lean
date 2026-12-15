/-
The hafnian as a sum over perfect matchings.

Edges of the complete graph on `Fin m` are pairs `(u, v)` with `u < v`.  For a set `R` of
vertices, `hafOn R x` is the sum over the perfect matchings `A` of `R` of the products
`∏ e ∈ A, x e`; the hafnian is `hafOn univ`.
-/
import PermN.TorusGen

open Finset Polynomial

noncomputable section

namespace Hafnian

variable {m : ℕ}

/-- The edges of the complete graph on `Fin m`. -/
abbrev Edge (m : ℕ) := {e : Fin m × Fin m // e.1 < e.2}

/-- The two end points of an edge. -/
def ends (e : Edge m) : Finset (Fin m) := {e.1.1, e.1.2}

theorem card_ends (e : Edge m) : (ends e).card = 2 :=
  Finset.card_pair (ne_of_lt e.2)

theorem mem_ends {e : Edge m} {v : Fin m} : v ∈ ends e ↔ v = e.1.1 ∨ v = e.1.2 := by
  simp [ends]

theorem ends_injective : Function.Injective (ends : Edge m → Finset (Fin m)) := by
  intro e f h
  have he : e.1.1.val < e.1.2.val := e.2
  have hf : f.1.1.val < f.1.2.val := f.2
  have h1 : e.1.1 ∈ ends f := h ▸ (mem_ends.mpr (Or.inl rfl))
  have h2 : e.1.2 ∈ ends f := h ▸ (mem_ends.mpr (Or.inr rfl))
  have h3 : f.1.1 ∈ ends e := h ▸ (mem_ends.mpr (Or.inl rfl))
  have h4 : f.1.2 ∈ ends e := h ▸ (mem_ends.mpr (Or.inr rfl))
  simp only [mem_ends, Fin.ext_iff] at h1 h2 h3 h4
  exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

/-- `A` is a perfect matching of the vertex set `R`. -/
def IsPM (R : Finset (Fin m)) (A : Finset (Edge m)) : Prop :=
  (∀ e ∈ A, ends e ⊆ R) ∧ ∀ v ∈ R, ∃! e, e ∈ A ∧ v ∈ ends e

open Classical in
/-- The set of the perfect matchings of `R`. -/
def PMs (R : Finset (Fin m)) : Finset (Finset (Edge m)) := univ.filter (IsPM R)

theorem mem_PMs {R : Finset (Fin m)} {A : Finset (Edge m)} : A ∈ PMs R ↔ IsPM R A := by
  classical
  simp [PMs]

theorem IsPM.disjoint {R : Finset (Fin m)} {A : Finset (Edge m)} (h : IsPM R A)
    {e f : Edge m} (he : e ∈ A) (hf : f ∈ A) (hne : e ≠ f) : Disjoint (ends e) (ends f) := by
  rw [Finset.disjoint_left]
  intro v hve hvf
  obtain ⟨g, -, hg⟩ := h.2 v (h.1 e he hve)
  exact hne ((hg e ⟨he, hve⟩).trans (hg f ⟨hf, hvf⟩).symm)

theorem IsPM.biUnion {R : Finset (Fin m)} {A : Finset (Edge m)} (h : IsPM R A) :
    A.biUnion ends = R := by
  ext v
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨e, he, hv⟩
    exact h.1 e he hv
  · intro hv
    obtain ⟨e, ⟨he, hve⟩, -⟩ := h.2 v hv
    exact ⟨e, he, hve⟩

theorem IsPM.card {R : Finset (Fin m)} {A : Finset (Edge m)} (h : IsPM R A) :
    2 * A.card = R.card := by
  rw [← h.biUnion, Finset.card_biUnion (fun e he f hf hne => h.disjoint he hf hne)]
  simp [card_ends, mul_comm]

/-- The weight of an edge for a vertex weight `φ`. -/
def wE (φ : Fin m → ℕ) (e : Edge m) : ℕ := φ e.1.1 + φ e.1.2

theorem sum_ends (φ : Fin m → ℕ) (e : Edge m) : ∑ v ∈ ends e, φ v = wE φ e := by
  rw [ends, Finset.sum_pair (ne_of_lt e.2), wE]

theorem IsPM.sum_wE {R : Finset (Fin m)} {A : Finset (Edge m)} (h : IsPM R A)
    (φ : Fin m → ℕ) : ∑ e ∈ A, wE φ e = ∑ v ∈ R, φ v := by
  rw [← h.biUnion, Finset.sum_biUnion (fun e he f hf hne => h.disjoint he hf hne)]
  exact Finset.sum_congr rfl fun e _ => (sum_ends φ e).symm

/-- The weight `2 ^ u + 2 ^ v` of the edge `(u, v)`. -/
def wS (e : Edge m) : ℕ := wE (fun v => 2 ^ v.val) e

theorem wS_injective : Function.Injective (wS : Edge m → ℕ) := by
  intro e f h
  have he : e.1.1.val < e.1.2.val := e.2
  have hf : f.1.1.val < f.1.2.val := f.2
  have h' : 2 ^ e.1.1.val + 2 ^ e.1.2.val = 2 ^ f.1.1.val + 2 ^ f.1.2.val := h
  have key : ∀ a b c d : ℕ, a < b → c < d → 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d → b ≤ d := by
    intro a b c d hab hcd heq
    by_contra hlt
    have hd : d + 1 ≤ b := by omega
    have h1 : 2 ^ (d + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hd
    have h2 : 2 ^ c < 2 ^ d := Nat.pow_lt_pow_right (by norm_num) hcd
    have h3 : 0 < 2 ^ a := pow_pos (by norm_num) a
    rw [pow_succ] at h1
    omega
  have hb : e.1.2.val = f.1.2.val :=
    le_antisymm (key _ _ _ _ he hf h') (key _ _ _ _ hf he h'.symm)
  rw [hb] at h'
  have ha : e.1.1.val = f.1.1.val :=
    Nat.pow_right_injective (le_refl 2) (Nat.add_right_cancel h')
  exact Subtype.ext (Prod.ext (Fin.ext ha) (Fin.ext hb))

section ring

variable {S : Type*} [CommRing S]

/-- The sum over the perfect matchings of `R`. -/
def hafOn (R : Finset (Fin m)) (x : Edge m → S) : S := ∑ A ∈ PMs R, ∏ e ∈ A, x e

/-- **The hafnian** of the complete graph on `Fin (2 * n)` with edge weights `x`. -/
def haf (n : ℕ) (x : Edge (2 * n) → S) : S := hafOn univ x

theorem hafOn_smul (R : Finset (Fin m)) (t : S) (x : Edge m → S) :
    hafOn R (t • x) = t ^ (R.card / 2) * hafOn R x := by
  rw [hafOn, hafOn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hc := (mem_PMs.mp hA).card
  have : A.card = R.card / 2 := by omega
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, this]

theorem haf_smul (n : ℕ) (t : S) (x : Edge (2 * n) → S) : haf n (t • x) = t ^ n * haf n x := by
  rw [haf, hafOn_smul, Finset.card_univ, Fintype.card_fin]
  simp [haf]

theorem hafOn_torus (R : Finset (Fin m)) (φ : Fin m → ℕ) (t : S) (x : Edge m → S) :
    hafOn R (fun e => t ^ wE φ e * x e) = t ^ (∑ v ∈ R, φ v) * hafOn R x := by
  rw [hafOn, hafOn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, (mem_PMs.mp hA).sum_wE]

/-- The polynomial `lam ↦ hafOn R (z + lam • y)`. -/
def lineH (R : Finset (Fin m)) (z y : Edge m → S) : S[X] :=
  hafOn R (fun e => C (z e) + X * C (y e))

theorem lineH_eval (R : Finset (Fin m)) (z y : Edge m → S) (lam : S) :
    (lineH R z y).eval lam = hafOn R (z + lam • y) := by
  simp only [lineH, hafOn, eval_finsetSum, eval_prod, eval_add, eval_mul, eval_C, eval_X,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- The coefficient of `lam ^ k` in `hafOn R (z + lam • y)`. -/
def coefH (k : ℕ) (R : Finset (Fin m)) (z y : Edge m → S) : S :=
  ∑ A ∈ PMs R, ∑ B ∈ A.powersetCard k, (∏ e ∈ B, y e) * ∏ e ∈ A \ B, z e

theorem lineH_coeff (k : ℕ) (R : Finset (Fin m)) (z y : Edge m → S) :
    (lineH R z y).coeff k = coefH k R z y := by
  classical
  rw [lineH, hafOn, finsetSum_coeff, coefH]
  refine Finset.sum_congr rfl fun A _ => ?_
  have h1 : ∏ e ∈ A, (C (z e) + X * C (y e))
      = ∑ B ∈ A.powerset, X ^ B.card * C ((∏ e ∈ B, y e) * ∏ e ∈ A \ B, z e) := by
    have := Finset.prod_add (fun e => X * C (y e)) (fun e => C (z e)) A
    simp only [add_comm (C (z _))]
    rw [this]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, C_mul, map_prod, map_prod, mul_assoc]
  rw [h1, finsetSum_coeff]
  simp only [coeff_X_pow_mul', coeff_C]
  rw [← Finset.sum_filter]
  have h2 : A.powerset.filter (fun B => B.card ≤ k) = A.powerset.filter (fun B => B.card ≤ k) :=
    rfl
  rw [Finset.sum_congr rfl (fun B hB => by
    rw [show (if k - B.card = 0 then ((∏ e ∈ B, y e) * ∏ e ∈ A \ B, z e) else 0)
      = if B.card = k then ((∏ e ∈ B, y e) * ∏ e ∈ A \ B, z e) else 0 from by
        have := (Finset.mem_filter.mp hB).2
        by_cases h : B.card = k
        · simp [h]
        · have : k - B.card ≠ 0 := by omega
          simp [h, this]])]
  rw [← Finset.sum_filter, Finset.filter_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext B
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
  constructor
  · rintro ⟨hB, -, hk⟩
    exact ⟨hB, hk⟩
  · rintro ⟨hB, hk⟩
    exact ⟨hB, hk.le, hk⟩

end ring

end Hafnian
