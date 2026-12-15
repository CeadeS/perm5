/-
The Erdős–Gallai bound by compression.

For vertices `i < j` the shift replaces every edge `{x, j}` by `{x, i}` when `{x, i}` is not
yet an edge.  A shift keeps the number of edges and creates no larger matching.  An edge
set that no shift changes is monotone, and for such a set the bound follows by counting.
-/
import Hafnian.Main7

open Finset

noncomputable section

namespace Hafnian

variable {m : ℕ}

/-! ### Edges from two vertices, exchange of two vertices -/

/-- The edge with the end points `a ≠ b`. -/
def mkE (a b : Fin m) (h : a ≠ b) : Edge m :=
  if hlt : a < b then ⟨(a, b), hlt⟩ else ⟨(b, a), lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h)⟩

theorem ends_mkE (a b : Fin m) (h : a ≠ b) : ends (mkE a b h) = {a, b} := by
  unfold mkE
  split_ifs
  · rfl
  · exact Finset.pair_comm b a

/-- The edge `e` after the exchange of the vertices `i` and `j`. -/
def swapE (i j : Fin m) (e : Edge m) : Edge m :=
  mkE (Equiv.swap i j e.1.1) (Equiv.swap i j e.1.2)
    (fun h => (ne_of_lt e.2) ((Equiv.swap i j).injective h))

theorem mem_ends_swapE (i j : Fin m) (e : Edge m) (v : Fin m) :
    v ∈ ends (swapE i j e) ↔ Equiv.swap i j v ∈ ends e := by
  rw [swapE, ends_mkE, Finset.mem_insert, Finset.mem_singleton, mem_ends]
  constructor
  · rintro (h | h)
    · left; rw [h, Equiv.swap_apply_self]
    · right; rw [h, Equiv.swap_apply_self]
  · rintro (h | h)
    · left; rw [← h, Equiv.swap_apply_self]
    · right; rw [← h, Equiv.swap_apply_self]

theorem swapE_swapE (i j : Fin m) (e : Edge m) : swapE i j (swapE i j e) = e := by
  apply ends_injective
  ext v
  rw [mem_ends_swapE, mem_ends_swapE, Equiv.swap_apply_self]

theorem swapE_injective (i j : Fin m) : Function.Injective (swapE i j : Edge m → Edge m) :=
  Function.LeftInverse.injective (swapE_swapE i j)

theorem swapE_eq_self {i j : Fin m} {e : Edge m} (hi : i ∉ ends e) (hj : j ∉ ends e) :
    swapE i j e = e := by
  apply ends_injective
  ext v
  rw [mem_ends_swapE]
  by_cases h1 : v = i
  · subst h1
    rw [Equiv.swap_apply_left]
    exact ⟨fun h => absurd h hj, fun h => absurd h hi⟩
  · by_cases h2 : v = j
    · subst h2
      rw [Equiv.swap_apply_right]
      exact ⟨fun h => absurd h hi, fun h => absurd h hj⟩
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem disjoint_swapE (i j : Fin m) {a b : Edge m} (h : Disjoint (ends a) (ends b)) :
    Disjoint (ends (swapE i j a)) (ends (swapE i j b)) := by
  rw [Finset.disjoint_left] at h ⊢
  intro v hva hvb
  exact h ((mem_ends_swapE i j a v).mp hva) ((mem_ends_swapE i j b v).mp hvb)

/-- The sum of the two end points. -/
def wtE (e : Edge m) : ℕ := e.1.1.val + e.1.2.val

theorem wtE_swapE_lt {i j : Fin m} (hij : i < j) {e : Edge m} (hj : j ∈ ends e)
    (hi : i ∉ ends e) : wtE (swapE i j e) < wtE e := by
  have hsum : ∀ f : Edge m, wtE f = ∑ v ∈ ends f, v.val := fun f => by
    rw [ends, Finset.sum_pair (ne_of_lt f.2), wtE]
  have hne : Equiv.swap i j e.1.1 ≠ Equiv.swap i j e.1.2 := fun h =>
    (ne_of_lt e.2) ((Equiv.swap i j).injective h)
  rw [hsum (swapE i j e), swapE, ends_mkE, Finset.sum_pair hne, wtE]
  have hij' : i.val < j.val := hij
  rw [mem_ends] at hj hi
  push Not at hi
  rcases hj with h | h
  · have h2 : e.1.2 ≠ j := fun h' => (ne_of_lt e.2) (h ▸ h'.symm ▸ rfl)
    rw [← h, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hi.2.symm h2]
    rw [h] at hij'
    omega
  · have h1 : e.1.1 ≠ j := fun h' => (ne_of_lt e.2) (h' ▸ h ▸ rfl)
    rw [← h, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hi.1.symm h1]
    rw [h] at hij'
    omega

/-! ### The shift -/

/-- The edge `e` is replaced by the shift. -/
def Moved (T : Finset (Edge m)) (i j : Fin m) (e : Edge m) : Prop :=
  j ∈ ends e ∧ i ∉ ends e ∧ swapE i j e ∉ T

open Classical in
/-- The image of an edge under the shift. -/
def shF (T : Finset (Edge m)) (i j : Fin m) (e : Edge m) : Edge m :=
  if Moved T i j e then swapE i j e else e

open Classical in
/-- The shift of an edge set. -/
def sh (T : Finset (Edge m)) (i j : Fin m) : Finset (Edge m) := T.image (shF T i j)

theorem shF_injOn (T : Finset (Edge m)) (i j : Fin m) :
    Set.InjOn (shF T i j) (T : Set (Edge m)) := by
  classical
  intro e he f hf h
  unfold shF at h
  by_cases h1 : Moved T i j e <;> by_cases h2 : Moved T i j f
  · rw [if_pos h1, if_pos h2] at h
    exact swapE_injective i j h
  · rw [if_pos h1, if_neg h2] at h
    exact absurd (h ▸ hf) h1.2.2
  · rw [if_neg h1, if_pos h2] at h
    exact absurd (h ▸ he) h2.2.2
  · rw [if_neg h1, if_neg h2] at h
    exact h

theorem card_sh (T : Finset (Edge m)) (i j : Fin m) : (sh T i j).card = T.card := by
  classical
  exact Finset.card_image_of_injOn (shF_injOn T i j)

/-- A shift creates no larger matching. -/
theorem hasMatching_sh (T : Finset (Edge m)) (i j : Fin m) (s : ℕ)
    (h : HasMatching (sh T i j) s) : HasMatching T s := by
  classical
  obtain ⟨N, hN, hcard, hmatch⟩ := h
  by_cases hsub : N ⊆ T
  · exact ⟨N, hsub, hcard, hmatch⟩
  obtain ⟨g, hgN, hgT⟩ := Finset.not_subset.mp hsub
  obtain ⟨e, heT, heg⟩ := Finset.mem_image.mp (hN hgN)
  have hmov : Moved T i j e := by
    by_contra hnot
    rw [shF, if_neg hnot] at heg
    exact hgT (heg ▸ heT)
  rw [shF, if_pos hmov] at heg
  have hig : i ∈ ends g := by
    rw [← heg, mem_ends_swapE, Equiv.swap_apply_left]
    exact hmov.1
  refine ⟨N.image (swapE i j), ?_, ?_, ?_⟩
  · intro h' hh'
    obtain ⟨h, hhN, rfl⟩ := Finset.mem_image.mp hh'
    by_cases hhg : h = g
    · rw [hhg, ← heg, swapE_swapE]
      exact heT
    · have hih : i ∉ ends h := fun hi =>
        Finset.disjoint_left.mp (hmatch h hhN g hgN hhg) hi hig
      obtain ⟨e', he'T, he'h⟩ := Finset.mem_image.mp (hN hhN)
      have hnm : ¬ Moved T i j e' := by
        intro hm
        rw [shF, if_pos hm] at he'h
        apply hih
        rw [← he'h, mem_ends_swapE, Equiv.swap_apply_left]
        exact hm.1
      rw [shF, if_neg hnm] at he'h
      rw [he'h] at he'T hnm
      by_cases hj : j ∈ ends h
      · by_contra hnot
        exact hnm ⟨hj, hih, hnot⟩
      · rw [swapE_eq_self hih hj]
        exact he'T
  · rw [Finset.card_image_of_injective _ (swapE_injective i j), hcard]
  · intro a' ha' b' hb' hne
    obtain ⟨a, haN, rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨b, hbN, rfl⟩ := Finset.mem_image.mp hb'
    exact disjoint_swapE i j (hmatch a haN b hbN (fun h => hne (h ▸ rfl)))

/-- The potential of an edge set. -/
def pot (T : Finset (Edge m)) : ℕ := ∑ e ∈ T, wtE e

theorem pot_sh_lt (T : Finset (Edge m)) {i j : Fin m} (hij : i < j)
    (h : ∃ e ∈ T, Moved T i j e) : pot (sh T i j) < pot T := by
  classical
  rw [pot, sh, Finset.sum_image (shF_injOn T i j), pot]
  apply Finset.sum_lt_sum
  · intro e _
    unfold shF
    split_ifs with hm
    · exact (wtE_swapE_lt hij hm.1 hm.2.1).le
    · exact le_refl _
  · obtain ⟨e, he, hm⟩ := h
    refine ⟨e, he, ?_⟩
    rw [shF, if_pos hm]
    exact wtE_swapE_lt hij hm.1 hm.2.1

/-! ### Stable edge sets -/

/-- No shift changes the edge set. -/
def Stable (T : Finset (Edge m)) : Prop :=
  ∀ i j : Fin m, i < j → ∀ e ∈ T, ¬ Moved T i j e

/-- The vertices `a` and `b` are adjacent. -/
def AdjE (T : Finset (Edge m)) (a b : Fin m) : Prop := ∃ e ∈ T, ends e = {a, b}

theorem AdjE.symm {T : Finset (Edge m)} {a b : Fin m} (h : AdjE T a b) : AdjE T b a := by
  obtain ⟨e, he, hends⟩ := h
  exact ⟨e, he, hends.trans (Finset.pair_comm a b)⟩

theorem stable_step {T : Finset (Edge m)} (hst : Stable T) {i j x : Fin m} (hij : i < j)
    (hxi : x ≠ i) (hxj : x ≠ j) (h : AdjE T x j) : AdjE T x i := by
  obtain ⟨e, he, hends⟩ := h
  have hj : j ∈ ends e := by rw [hends]; simp
  have hi : i ∉ ends e := by
    rw [hends, Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · exact hxi h.symm
    · exact (ne_of_lt hij) h
  have hmem : swapE i j e ∈ T := by
    by_contra hnot
    exact hst i j hij e he ⟨hj, hi, hnot⟩
  refine ⟨swapE i j e, hmem, ?_⟩
  ext v
  rw [mem_ends_swapE, hends]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h)
    · left
      have := congrArg (Equiv.swap i j) h
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne hxi hxj] at this
    · right
      have := congrArg (Equiv.swap i j) h
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
  · rintro (h | h)
    · left
      rw [h, Equiv.swap_apply_of_ne_of_ne hxi hxj]
    · right
      rw [h, Equiv.swap_apply_left]

/-- A stable edge set is monotone: smaller end points give an edge again. -/
theorem stable_mono {T : Finset (Edge m)} (hst : Stable T) {x y a b : Fin m} (hxy : x < y)
    (hax : a ≤ x) (hby : b ≤ y) (hab : a < b) (h : AdjE T x y) : AdjE T a b := by
  rcases eq_or_lt_of_le hby with hby' | hby'
  · rw [hby']
    rcases eq_or_lt_of_le hax with hax' | hax'
    · rw [hax']; exact h
    · exact (stable_step hst hax' (ne_of_gt (lt_trans hax' hxy)) (ne_of_gt hxy) h.symm).symm
  · by_cases hbx : b = x
    · rw [hbx]
      rw [hbx] at hab
      exact (stable_step hst (lt_trans hab hxy) (ne_of_gt hab) (ne_of_lt hxy) h).symm
    · have h1 : AdjE T x b := stable_step hst hby' (Ne.symm hbx) (ne_of_lt hxy) h
      rcases eq_or_lt_of_le hax with hax' | hax'
      · rw [hax']; exact h1
      · exact (stable_step hst hax' (ne_of_gt hab) hbx h1.symm).symm

/-- Without a matching of size `t + 1`, one of the edges `{a, 2 t + 1 - a}` is missing. -/
theorem exists_diag (T : Finset (Edge m)) (t : ℕ) (hm : 2 * t + 2 ≤ m)
    (hno : ¬ HasMatching T (t + 1)) :
    ∃ a : Fin (t + 1), ¬ AdjE T (⟨a.val, by have := a.isLt; omega⟩ : Fin m)
      ⟨2 * t + 1 - a.val, by omega⟩ := by
  classical
  by_contra hall
  push Not at hall
  choose e heT hends using hall
  have hinj : Function.Injective e := by
    intro a a' h
    have h1 := hends a
    rw [h, hends a'] at h1
    have h2 : (⟨a.val, by have := a.isLt; omega⟩ : Fin m)
        ∈ ({⟨a'.val, by have := a'.isLt; omega⟩, ⟨2 * t + 1 - a'.val, by omega⟩}
          : Finset (Fin m)) := by
      rw [h1]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq] at h2
    have := a.isLt
    have := a'.isLt
    exact Fin.ext (by omega)
  apply hno
  refine ⟨univ.image e, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
    exact heT a
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · intro x hx y hy hne
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a', -, rfl⟩ := Finset.mem_image.mp hy
    have haa : a ≠ a' := fun h => hne (h ▸ rfl)
    have hv : a.val ≠ a'.val := fun h => haa (Fin.ext h)
    have := a.isLt
    have := a'.isLt
    rw [hends a, hends a', Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hv1 hv2
    omega

/-- Among the edge sets of the same size without a matching of size `t + 1`, one of minimal
potential is stable. -/
theorem exists_stable (T : Finset (Edge m)) (t : ℕ) (hno : ¬ HasMatching T (t + 1)) :
    ∃ T₀ : Finset (Edge m), T₀.card = T.card ∧ ¬ HasMatching T₀ (t + 1) ∧ Stable T₀ := by
  classical
  let Fam : Finset (Finset (Edge m)) :=
    univ.filter fun T' => T'.card = T.card ∧ ¬ HasMatching T' (t + 1)
  have hne : Fam.Nonempty := ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hno⟩⟩
  obtain ⟨T₀, hT₀, hmin⟩ := Finset.exists_min_image Fam pot hne
  obtain ⟨-, hcard, hno₀⟩ := Finset.mem_filter.mp hT₀
  refine ⟨T₀, hcard, hno₀, ?_⟩
  intro i j hij e he hmov
  have hlt := pot_sh_lt T₀ hij ⟨e, he, hmov⟩
  have hmem : sh T₀ i j ∈ Fam :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (card_sh T₀ i j).trans hcard,
      fun h => hno₀ (hasMatching_sh T₀ i j _ h)⟩
  have := hmin _ hmem
  omega

/-- **The Erdős–Gallai bound**, in the form that the count is over an explicit set. -/
theorem eg_bound (T : Finset (Edge m)) (t : ℕ) (hm : 2 * t + 2 ≤ m)
    (hno : ¬ HasMatching T (t + 1)) (B : ℕ)
    (hB : ∀ a : Fin (t + 1), (univ.filter fun e : Edge m =>
      e.1.1.val < a.val ∨ e.1.2.val < 2 * t + 1 - a.val).card ≤ B) : T.card ≤ B := by
  classical
  obtain ⟨T₀, hcard, hno₀, hst⟩ := exists_stable T t hno
  obtain ⟨a, ha⟩ := exists_diag T₀ t hm hno₀
  rw [← hcard]
  refine le_trans (Finset.card_le_card ?_) (hB a)
  intro e he
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  by_contra hnot
  push Not at hnot
  apply ha
  have hlt := a.isLt
  exact stable_mono hst e.2 (Fin.le_def.mpr hnot.1) (Fin.le_def.mpr hnot.2)
    (Fin.lt_def.mpr (by show a.val < 2 * t + 1 - a.val; omega)) ⟨e, he, rfl⟩

/-- The Erdős–Gallai bounds for graphs on 14 vertices. -/
theorem eg14 : EG14 := by
  intro T
  refine ⟨fun h => eg_bound T 5 (by norm_num) h 55 (by decide),
    fun h => eg_bound T 4 (by norm_num) h 46 (by decide),
    fun h => eg_bound T 3 (by norm_num) h 36 (by decide)⟩

end Hafnian
