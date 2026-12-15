/-
The coefficients of `hafOn R (z + lam • y)` at the indicator `z` of a matching `M`:
the coefficient of `lam ^ k` is the hafnian of `y` on the vertices not covered by `M`.
-/
import Hafnian.Basic

open Finset Polynomial

noncomputable section

namespace Hafnian

variable {m : ℕ}

/-- A set of pairwise disjoint edges. -/
def IsMatching (M : Finset (Edge m)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (ends e) (ends f)

/-- The vertices covered by `M`. -/
def verts (M : Finset (Edge m)) : Finset (Fin m) := M.biUnion ends

/-- The vertices not covered by `M`. -/
def free (M : Finset (Edge m)) : Finset (Fin m) := univ \ verts M

theorem mem_verts {M : Finset (Edge m)} {v : Fin m} : v ∈ verts M ↔ ∃ e ∈ M, v ∈ ends e := by
  simp [verts]

theorem mem_free {M : Finset (Edge m)} {v : Fin m} : v ∈ free M ↔ ∀ e ∈ M, v ∉ ends e := by
  simp [free, mem_verts]

theorem IsMatching.card_verts {M : Finset (Edge m)} (h : IsMatching M) :
    (verts M).card = 2 * M.card := by
  rw [verts, Finset.card_biUnion (fun e he f hf hne => h e he f hf hne)]
  simp [card_ends, mul_comm]

theorem IsMatching.card_free {M : Finset (Edge m)} (h : IsMatching M) :
    (free M).card + 2 * M.card = m := by
  have h1 : (free M).card = (univ : Finset (Fin m)).card - (verts M).card :=
    Finset.card_sdiff_of_subset (Finset.subset_univ _)
  have h2 := Finset.card_le_card (Finset.subset_univ (verts M))
  rw [Finset.card_univ, Fintype.card_fin] at h1 h2
  rw [h.card_verts] at h1 h2
  omega

theorem IsPM.isMatching {R : Finset (Fin m)} {A : Finset (Edge m)} (h : IsPM R A) :
    IsMatching A := fun _ he _ hf hne => h.disjoint he hf hne

theorem IsMatching.subset {M N : Finset (Edge m)} (h : IsMatching M) (hN : N ⊆ M) :
    IsMatching N := fun e he f hf hne => h e (hN he) f (hN hf) hne

/-- `S` contains `t` pairwise disjoint edges. -/
def HasMatching (S : Finset (Edge m)) (t : ℕ) : Prop :=
  ∃ M : Finset (Edge m), M ⊆ S ∧ M.card = t ∧ IsMatching M

section ring

variable {S : Type*} [CommRing S]

/-- The indicator of a set of edges. -/
def ind (M : Finset (Edge m)) : Edge m → S := fun e => if e ∈ M then 1 else 0

open Classical in
/-- The hafnian of the indicator of a set of at most `|R| / 2` edges. -/
theorem hafOn_ind (R : Finset (Fin m)) (B₀ : Finset (Edge m)) (hc : 2 * B₀.card ≤ R.card) :
    hafOn R (ind B₀ : Edge m → S) = if IsPM R B₀ then 1 else 0 := by
  have h1 : ∀ A ∈ PMs R, ∏ e ∈ A, (ind B₀ : Edge m → S) e = if A = B₀ then 1 else 0 := by
    intro A hA
    simp only [ind, Finset.prod_boole]
    have hcA := (mem_PMs.mp hA).card
    by_cases hAB : A = B₀
    · subst hAB
      simp
    · rw [if_neg hAB, if_neg]
      intro hsub
      exact hAB (Finset.eq_of_subset_of_card_le hsub (by omega))
  rw [hafOn, Finset.sum_congr rfl h1, Finset.sum_ite_eq']
  simp [mem_PMs]

open Classical in
/-- The coefficient of `lam ^ k` at the indicator of `M`, as a sum over the perfect
matchings that contain `M`. -/
theorem coefH_ind (k : ℕ) (R : Finset (Fin m)) (M : Finset (Edge m))
    (hc : ∀ A ∈ PMs R, A.card = M.card + k) (y : Edge m → S) :
    coefH k R (ind M) y = ∑ A ∈ (PMs R).filter (fun A => M ⊆ A), ∏ e ∈ A \ M, y e := by
  rw [coefH, Finset.sum_filter]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hcA := hc A hA
  have hprod : ∀ B ∈ A.powersetCard k, ∏ e ∈ A \ B, (ind M : Edge m → S) e
      = if B = A \ M ∧ M ⊆ A then 1 else 0 := by
    intro B hB
    obtain ⟨hBA, hBk⟩ := Finset.mem_powersetCard.mp hB
    simp only [ind, Finset.prod_boole]
    have hcard : (A \ B).card = M.card := by
      rw [Finset.card_sdiff_of_subset hBA]; omega
    by_cases hsub : ∀ e ∈ A \ B, e ∈ M
    · have heq : A \ B = M := Finset.eq_of_subset_of_card_le hsub (by omega)
      have hMA : M ⊆ A := heq ▸ Finset.sdiff_subset
      have hB' : B = A \ M := by
        rw [← heq, Finset.sdiff_sdiff_eq_self hBA]
      rw [if_pos hsub, if_pos ⟨hB', hMA⟩]
    · rw [if_neg hsub, if_neg]
      rintro ⟨hB', hMA⟩
      apply hsub
      intro e he
      rw [hB', Finset.sdiff_sdiff_eq_self hMA] at he
      exact he
  rw [Finset.sum_congr rfl (fun B hB => by rw [hprod B hB])]
  by_cases hMA : M ⊆ A
  · rw [if_pos hMA, Finset.sum_eq_single (A \ M)]
    · simp [hMA]
    · intro B _ hne
      simp [hne]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset, ?_⟩
      rw [Finset.card_sdiff_of_subset hMA]; omega
  · rw [if_neg hMA]
    apply Finset.sum_eq_zero
    intro B _
    simp [hMA]

open Classical in
/-- Perfect matchings that contain a matching `M` are the perfect matchings of the free
vertices, together with `M`. -/
theorem sum_PMs_superset (M : Finset (Edge m)) (hM : IsMatching M) (y : Edge m → S) :
    ∑ A ∈ (PMs univ).filter (fun A => M ⊆ A), ∏ e ∈ A \ M, y e = hafOn (free M) y := by
  rw [hafOn]
  refine Finset.sum_bij' (fun A _ => A \ M) (fun B _ => M ∪ B) ?_ ?_ ?_ ?_ ?_
  · -- `A \ M` is a perfect matching of the free vertices
    intro A hA
    obtain ⟨hA1, hMA⟩ := Finset.mem_filter.mp hA
    have hPM := mem_PMs.mp hA1
    rw [mem_PMs]
    constructor
    · intro e he v hv
      obtain ⟨heA, heM⟩ := Finset.mem_sdiff.mp he
      rw [mem_free]
      intro f hf hvf
      have hne : e ≠ f := fun h => heM (h ▸ hf)
      exact Finset.disjoint_left.mp (hPM.disjoint heA (hMA hf) hne) hv hvf
    · intro v hv
      obtain ⟨e, ⟨heA, hve⟩, huniq⟩ := hPM.2 v (Finset.mem_univ v)
      have heM : e ∉ M := fun h => (mem_free.mp hv) e h hve
      refine ⟨e, ⟨Finset.mem_sdiff.mpr ⟨heA, heM⟩, hve⟩, ?_⟩
      rintro f ⟨hf, hvf⟩
      exact huniq f ⟨(Finset.mem_sdiff.mp hf).1, hvf⟩
  · -- `M ∪ B` is a perfect matching that contains `M`
    intro B hB
    have hPM := mem_PMs.mp hB
    rw [Finset.mem_filter, mem_PMs]
    refine ⟨⟨fun e _ => Finset.subset_univ _, ?_⟩, Finset.subset_union_left⟩
    intro v _
    by_cases hv : v ∈ verts M
    · obtain ⟨e, heM, hve⟩ := mem_verts.mp hv
      refine ⟨e, ⟨Finset.mem_union_left _ heM, hve⟩, ?_⟩
      rintro f ⟨hf, hvf⟩
      rcases Finset.mem_union.mp hf with hfM | hfB
      · by_contra hne
        exact Finset.disjoint_left.mp (hM f hfM e heM hne) hvf hve
      · have := hPM.1 f hfB hvf
        exact absurd heM (fun h => (mem_free.mp this) e h hve)
    · have hvf : v ∈ free M := by simp [free, hv]
      obtain ⟨e, ⟨heB, hve⟩, huniq⟩ := hPM.2 v hvf
      refine ⟨e, ⟨Finset.mem_union_right _ heB, hve⟩, ?_⟩
      rintro f ⟨hf, hvf'⟩
      rcases Finset.mem_union.mp hf with hfM | hfB
      · exact absurd (mem_verts.mpr ⟨f, hfM, hvf'⟩) hv
      · exact huniq f ⟨hfB, hvf'⟩
  · intro A hA
    exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hA).2
  · intro B hB
    have hPM := mem_PMs.mp hB
    have hdisj : Disjoint M B := by
      rw [Finset.disjoint_left]
      intro e heM heB
      have h1 : e.1.1 ∈ free M := hPM.1 e heB (mem_ends.mpr (Or.inl rfl))
      exact (mem_free.mp h1) e heM (mem_ends.mpr (Or.inl rfl))
    exact Finset.union_sdiff_cancel_left hdisj
  · intro A hA
    rfl

/-- **The coefficient at a matching.** If `M` is a matching with `m = 2 (|M| + k)`, then the
coefficient of `lam ^ k` in `hafOn univ (ind M + lam • y)` is the hafnian of `y` on the
vertices not covered by `M`. -/
theorem coefH_matching (k : ℕ) (M : Finset (Edge m)) (hM : IsMatching M)
    (hk : 2 * (M.card + k) = m) (y : Edge m → S) :
    coefH k univ (ind M) y = hafOn (free M) y := by
  classical
  rw [coefH_ind k univ M (fun A hA => by
    have := (mem_PMs.mp hA).card
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega) y, sum_PMs_superset M hM y]

end ring

end Hafnian
