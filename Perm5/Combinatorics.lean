/-
Lemma 6, combinatorial part: König-type statements for subsets of the 5×5 grid,
derived from Hall's marriage theorem.
-/
import Perm5.Basic

open Finset

namespace Perm5

/-- Pattern: a matching of size 2 in standard position. -/
def P2 (p : Cell) : Prop := p = (0, 0) ∨ p = (1, 1)
/-- Pattern: a matching of size 3 in standard position. -/
def P3 (p : Cell) : Prop := p = (0, 0) ∨ p = (1, 1) ∨ p = (2, 2)
/-- Pattern: a matching of size 4 in standard position. -/
def P4 (p : Cell) : Prop := p = (0, 0) ∨ p = (1, 1) ∨ p = (2, 2) ∨ p = (3, 3)
/-- Pattern: the first three rows without the cell `(0,4)`. -/
def PR (p : Cell) : Prop := p.1.val < 3 ∧ ¬(p.1 = 0 ∧ p.2 = 4)
/-- Pattern: the first three columns without the cell `(4,0)`. -/
def PC (p : Cell) : Prop := PR (p.2, p.1)

instance : DecidablePred P2 := fun p => by unfold P2; infer_instance
instance : DecidablePred P3 := fun p => by unfold P3; infer_instance
instance : DecidablePred P4 := fun p => by unfold P4; infer_instance
instance : DecidablePred PR := fun p => by unfold PR; infer_instance
instance : DecidablePred PC := fun p => by unfold PC; infer_instance

/-- The pattern `P` embeds into `S` after permuting rows and columns. -/
def Emb (P : Cell → Prop) (S : Finset Cell) : Prop :=
  ∃ ρ γ : Equiv.Perm (Fin 5), ∀ p, P p → (ρ p.1, γ p.2) ∈ S

/-- Hall's theorem with deficiency: a matching of size `t` or a small cover. -/
theorem matching_or_cover (S : Finset Cell) (t : ℕ) (ht : t ≤ 5) :
    (∃ f : Fin t → Cell, (∀ k, f k ∈ S) ∧ Function.Injective (fun k => (f k).1) ∧
        Function.Injective (fun k => (f k).2)) ∨
    (∃ A N : Finset (Fin 5), (∀ p ∈ S, p.1 ∈ A → p.2 ∈ N) ∧ N.card + 6 ≤ A.card + t) := by
  classical
  let nb : Fin 5 → Finset (Fin 5 ⊕ Fin (5 - t)) := fun i =>
    (S.filter (fun p => p.1 = i)).image (fun p => Sum.inl p.2) ∪ Finset.univ.image Sum.inr
  by_cases hH : ∀ s : Finset (Fin 5), s.card ≤ (s.biUnion nb).card
  · left
    obtain ⟨f, hfinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective nb).mp hH
    let A' : Finset (Fin 5) := Finset.univ.filter (fun i => (f i).isLeft)
    have hcompl : (A'ᶜ).card ≤ 5 - t := by
      have h1 : (A'ᶜ).card ≤ (Finset.univ.image (Sum.inr : Fin (5 - t) → Fin 5 ⊕ Fin (5 - t))).card := by
        apply Finset.card_le_card_of_injOn (fun i => f i)
        · intro i hi
          have hi' : ¬(f i).isLeft := by simpa [A'] using hi
          cases hfi : f i with
          | inl j => simp [hfi] at hi'
          | inr j => exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hfi.symm⟩
        · intro i _ j _ h
          exact hfinj h
      have h2 : (Finset.univ.image (Sum.inr : Fin (5 - t) → Fin 5 ⊕ Fin (5 - t))).card ≤ 5 - t := by
        have := Finset.card_image_le (s := (Finset.univ : Finset (Fin (5 - t))))
          (f := (Sum.inr : Fin (5 - t) → Fin 5 ⊕ Fin (5 - t)))
        simpa using this
      omega
    have hcard : t ≤ A'.card := by
      have := Finset.card_add_card_compl A'
      simp only [Fintype.card_fin] at this
      omega
    obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq hcard
    have hex : ∀ k : Fin t, ∃ j, f (B.orderEmbOfFin hB k) = Sum.inl j ∧
        (B.orderEmbOfFin hB k, j) ∈ S := by
      intro k
      have hmem : B.orderEmbOfFin hB k ∈ A' := hBA (Finset.orderEmbOfFin_mem B hB k)
      have hleft : (f (B.orderEmbOfFin hB k)).isLeft := by simpa [A'] using hmem
      have hnb := hf (B.orderEmbOfFin hB k)
      cases hfi : f (B.orderEmbOfFin hB k) with
      | inl j =>
        refine ⟨j, rfl, ?_⟩
        rw [hfi] at hnb
        simp only [nb, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, Sum.inl.injEq, reduceCtorEq, exists_false, or_false] at hnb
        obtain ⟨p, ⟨hpS, hp1⟩, hp2⟩ := hnb
        have : p = (B.orderEmbOfFin hB k, j) := Prod.ext hp1 hp2
        rw [← this]; exact hpS
      | inr j => simp [hfi] at hleft
    choose j hj hjS using hex
    refine ⟨fun k => (B.orderEmbOfFin hB k, j k), hjS, ?_, ?_⟩
    · intro k k' h
      exact (B.orderEmbOfFin hB).injective h
    · intro k k' h
      have h' : j k = j k' := h
      have : f (B.orderEmbOfFin hB k) = f (B.orderEmbOfFin hB k') := by
        rw [hj k, hj k', h']
      exact (B.orderEmbOfFin hB).injective (hfinj this)
  · right
    push Not at hH
    obtain ⟨s, hs⟩ := hH
    refine ⟨s, Finset.univ.filter (fun j => ∃ i ∈ s, (i, j) ∈ S), ?_, ?_⟩
    · intro p hp hpA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨p.1, hpA, hp⟩
    · have hne : s.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        simp [h] at hs
      obtain ⟨i0, hi0⟩ := hne
      set N := Finset.univ.filter (fun j => ∃ i ∈ s, (i, j) ∈ S) with hN
      have hsub : N.image (Sum.inl : Fin 5 → Fin 5 ⊕ Fin (5 - t))
          ∪ Finset.univ.image (Sum.inr : Fin (5 - t) → Fin 5 ⊕ Fin (5 - t)) ⊆ s.biUnion nb := by
        intro x hx
        rw [Finset.mem_union] at hx
        rw [Finset.mem_biUnion]
        rcases hx with hx | hx
        · obtain ⟨j, hjN, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨i, his, hij⟩ := (Finset.mem_filter.mp hjN).2
          refine ⟨i, his, ?_⟩
          simp only [nb, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
          exact Or.inl ⟨(i, j), ⟨hij, rfl⟩, rfl⟩
        · exact ⟨i0, hi0, Finset.mem_union_right _ hx⟩
      have hdisj : Disjoint (N.image (Sum.inl : Fin 5 → Fin 5 ⊕ Fin (5 - t)))
          (Finset.univ.image (Sum.inr : Fin (5 - t) → Fin 5 ⊕ Fin (5 - t))) := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨j', _, h⟩ := Finset.mem_image.mp hx'
        simp at h
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
        Fintype.card_fin] at hc
      omega

/-- A cover bounds the number of cells. -/
theorem card_le_of_cover (S : Finset Cell) (A N : Finset (Fin 5))
    (h : ∀ p ∈ S, p.1 ∈ A → p.2 ∈ N) : S.card ≤ A.card * N.card + (5 - A.card) * 5 := by
  classical
  have hsub : S ⊆ A ×ˢ N ∪ Aᶜ ×ˢ (Finset.univ : Finset (Fin 5)) := by
    intro p hp
    by_cases hpA : p.1 ∈ A
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hpA, h p hp hpA⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_product.mpr ⟨Finset.mem_compl.mpr hpA, Finset.mem_univ _⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (A ×ˢ N) (Aᶜ ×ˢ (Finset.univ : Finset (Fin 5)))
  rw [Finset.card_product, Finset.card_product, Finset.card_compl, Finset.card_univ,
    Fintype.card_fin] at h2
  omega

theorem perm_of_inj (v : Fin 5 → Fin 5) (hv : Function.Injective v) :
    ∃ ρ : Equiv.Perm (Fin 5), ∀ k, ρ k = v k :=
  ⟨Equiv.ofBijective v (Finite.injective_iff_bijective.mp hv), fun _ => rfl⟩

theorem complete2 : ∀ a b : Fin 5, a ≠ b → ∃ c d e, Function.Injective ![a, b, c, d, e] := by
  decide

theorem complete3 : ∀ a b c : Fin 5, Function.Injective ![a, b, c] →
    ∃ d e, Function.Injective ![a, b, c, d, e] := by
  decide

theorem complete4 : ∀ a b c d : Fin 5, Function.Injective ![a, b, c, d] →
    ∃ e, Function.Injective ![a, b, c, d, e] := by
  decide

theorem emb2 (S : Finset Cell) (h : 6 ≤ S.card) : Emb P2 S := by
  rcases matching_or_cover S 2 (by norm_num) with ⟨f, hfS, hrow, hcol⟩ | ⟨A, N, hcov, hAN⟩
  · have hr : (f 0).1 ≠ (f 1).1 := fun h => by simpa using hrow h
    have hc : (f 0).2 ≠ (f 1).2 := fun h => by simpa using hcol h
    obtain ⟨c, d, e, hv⟩ := complete2 _ _ hr
    obtain ⟨c', d', e', hv'⟩ := complete2 _ _ hc
    obtain ⟨ρ, hρ⟩ := perm_of_inj _ hv
    obtain ⟨γ, hγ⟩ := perm_of_inj _ hv'
    refine ⟨ρ, γ, ?_⟩
    rintro p (rfl | rfl)
    · simpa [hρ, hγ] using hfS 0
    · simpa [hρ, hγ] using hfS 1
  · exfalso
    have hc := card_le_of_cover S A N hcov
    have hA : A.card ≤ 5 := by simpa using Finset.card_le_univ A
    have hN : N.card ≤ 5 := by simpa using Finset.card_le_univ N
    generalize A.card = a at *
    generalize N.card = n at *
    interval_cases a <;> interval_cases n <;> omega

theorem emb3 (S : Finset Cell) (h : 11 ≤ S.card) : Emb P3 S := by
  rcases matching_or_cover S 3 (by norm_num) with ⟨f, hfS, hrow, hcol⟩ | ⟨A, N, hcov, hAN⟩
  · have hr : Function.Injective ![(f 0).1, (f 1).1, (f 2).1] := by
      have : ![(f 0).1, (f 1).1, (f 2).1] = fun k => (f k).1 := by
        funext k; fin_cases k <;> rfl
      rw [this]; exact hrow
    have hc : Function.Injective ![(f 0).2, (f 1).2, (f 2).2] := by
      have : ![(f 0).2, (f 1).2, (f 2).2] = fun k => (f k).2 := by
        funext k; fin_cases k <;> rfl
      rw [this]; exact hcol
    obtain ⟨d, e, hv⟩ := complete3 _ _ _ hr
    obtain ⟨d', e', hv'⟩ := complete3 _ _ _ hc
    obtain ⟨ρ, hρ⟩ := perm_of_inj _ hv
    obtain ⟨γ, hγ⟩ := perm_of_inj _ hv'
    refine ⟨ρ, γ, ?_⟩
    rintro p (rfl | rfl | rfl)
    · simpa [hρ, hγ] using hfS 0
    · simpa [hρ, hγ] using hfS 1
    · simpa [hρ, hγ] using hfS 2
  · exfalso
    have hc := card_le_of_cover S A N hcov
    have hA : A.card ≤ 5 := by simpa using Finset.card_le_univ A
    have hN : N.card ≤ 5 := by simpa using Finset.card_le_univ N
    generalize A.card = a at *
    generalize N.card = n at *
    interval_cases a <;> interval_cases n <;> omega

theorem three_of (R : Finset (Fin 5)) (hR : R.card = 3) (r : Fin 5) :
    ∃ r1 r2 r3, Function.Injective ![r1, r2, r3] ∧ r1 ∈ R ∧ r2 ∈ R ∧ r3 ∈ R ∧
      (r ∈ R → r = r1) := by
  classical
  have hinj : ∀ u v w : Fin 5, u ≠ v → u ≠ w → v ≠ w → Function.Injective ![u, v, w] := by
    decide
  by_cases hr : r ∈ R
  · have h2 : (R.erase r).card = 2 := by rw [Finset.card_erase_of_mem hr, hR]
    obtain ⟨u, v, huv, he⟩ := Finset.card_eq_two.mp h2
    have hu : u ∈ R.erase r := by rw [he]; simp
    have hv : v ∈ R.erase r := by rw [he]; simp
    rw [Finset.mem_erase] at hu hv
    exact ⟨r, u, v, hinj _ _ _ (Ne.symm hu.1) (Ne.symm hv.1) huv, hr, hu.2, hv.2, fun _ => rfl⟩
  · obtain ⟨u, v, w, huv, huw, hvw, he⟩ := Finset.card_eq_three.mp hR
    refine ⟨u, v, w, hinj _ _ _ huv huw hvw, ?_, ?_, ?_, fun h => absurd h hr⟩ <;>
      (rw [he]; simp)

/-- Three rows covering at least 14 cells. -/
theorem rowcase (S : Finset Cell) (R : Finset (Fin 5)) (hR : R.card = 3)
    (hsub : ∀ p ∈ S, p.1 ∈ R) (h14 : 14 ≤ S.card) : Emb PR S := by
  classical
  set Full : Finset Cell := R ×ˢ (Finset.univ : Finset (Fin 5)) with hFull
  have hSF : S ⊆ Full := fun p hp =>
    Finset.mem_product.mpr ⟨hsub p hp, Finset.mem_univ _⟩
  have hcardF : Full.card = 15 := by
    rw [hFull, Finset.card_product, hR, Finset.card_univ, Fintype.card_fin]
  have hmiss : (Full \ S).card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset hSF]; omega
  obtain ⟨x, hx⟩ := Finset.card_le_one_iff_subset_singleton.mp hmiss
  obtain ⟨r1, r2, r3, hinj, h1, h2, h3, hxr⟩ := three_of R hR x.1
  obtain ⟨d, e, hv⟩ := complete3 _ _ _ hinj
  obtain ⟨ρ, hρ⟩ := perm_of_inj _ hv
  refine ⟨ρ, Equiv.swap 4 x.2, ?_⟩
  rintro ⟨i, j⟩ ⟨hi, hij⟩
  simp only at hi hij ⊢
  have hρR : ρ i ∈ R := by
    rw [hρ]
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
    · simp at hi
    · simp at hi
  by_contra hnot
  have hmem : (ρ i, Equiv.swap 4 x.2 j) ∈ Full \ S :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨hρR, Finset.mem_univ _⟩, hnot⟩
  have hxeq := Finset.mem_singleton.mp (hx hmem)
  have hx1 : ρ i = x.1 := congrArg Prod.fst hxeq
  have hx2 : Equiv.swap 4 x.2 j = x.2 := congrArg Prod.snd hxeq
  have hj : j = 4 := by
    have : Equiv.swap 4 x.2 j = Equiv.swap 4 x.2 4 := by rw [hx2, Equiv.swap_apply_left]
    exact (Equiv.swap 4 x.2).injective this
  have hi0 : i = 0 := by
    have hxR : x.1 ∈ R := hx1 ▸ hρR
    have : ρ i = ρ 0 := by rw [hx1, hxr hxR, hρ]; rfl
    exact ρ.injective this
  exact hij ⟨hi0, hj⟩

theorem colcase (S : Finset Cell) (R : Finset (Fin 5)) (hR : R.card = 3)
    (hsub : ∀ p ∈ S, p.2 ∈ R) (h14 : 14 ≤ S.card) : Emb PC S := by
  classical
  have hinj : Function.Injective (Prod.swap : Cell → Cell) := Prod.swap_injective
  obtain ⟨ρ, γ, h⟩ := rowcase (S.image Prod.swap) R hR
    (by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      exact hsub q hq)
    (by rw [Finset.card_image_of_injective _ hinj]; exact h14)
  refine ⟨γ, ρ, ?_⟩
  intro p hp
  have := h (p.2, p.1) hp
  obtain ⟨q, hq, hqe⟩ := Finset.mem_image.mp this
  have : q = (γ p.1, ρ p.2) := by
    have := congrArg Prod.swap hqe
    simpa using this
  rw [← this]; exact hq

/-- At least 14 cells: a 4-matching, or (at most 15 cells and) three full lines up to one
cell. -/
theorem emb4 (S : Finset Cell) (h : 14 ≤ S.card) :
    Emb P4 S ∨ (S.card ≤ 15 ∧ (Emb PR S ∨ Emb PC S)) := by
  classical
  rcases matching_or_cover S 4 (by norm_num) with ⟨f, hfS, hrow, hcol⟩ | ⟨A, N, hcov, hAN⟩
  · left
    have hr : Function.Injective ![(f 0).1, (f 1).1, (f 2).1, (f 3).1] := by
      have : ![(f 0).1, (f 1).1, (f 2).1, (f 3).1] = fun k => (f k).1 := by
        funext k; fin_cases k <;> rfl
      rw [this]; exact hrow
    have hc : Function.Injective ![(f 0).2, (f 1).2, (f 2).2, (f 3).2] := by
      have : ![(f 0).2, (f 1).2, (f 2).2, (f 3).2] = fun k => (f k).2 := by
        funext k; fin_cases k <;> rfl
      rw [this]; exact hcol
    obtain ⟨e, hv⟩ := complete4 _ _ _ _ hr
    obtain ⟨e', hv'⟩ := complete4 _ _ _ _ hc
    obtain ⟨ρ, hρ⟩ := perm_of_inj _ hv
    obtain ⟨γ, hγ⟩ := perm_of_inj _ hv'
    refine ⟨ρ, γ, ?_⟩
    rintro p (rfl | rfl | rfl | rfl)
    · simpa [hρ, hγ] using hfS 0
    · simpa [hρ, hγ] using hfS 1
    · simpa [hρ, hγ] using hfS 2
    · simpa [hρ, hγ] using hfS 3
  · right
    have hc := card_le_of_cover S A N hcov
    have hA : A.card ≤ 5 := by simpa using Finset.card_le_univ A
    have hN : N.card ≤ 5 := by simpa using Finset.card_le_univ N
    have hcases : (A.card = 2 ∧ N.card = 0) ∨ (A.card = 5 ∧ N.card = 3) := by
      generalize A.card = a at *
      generalize N.card = n at *
      interval_cases a <;> interval_cases n <;> omega
    have h15 : S.card ≤ 15 := by
      rcases hcases with ⟨ha, hn⟩ | ⟨ha, hn⟩ <;> rw [ha, hn] at hc <;> omega
    refine ⟨h15, ?_⟩
    rcases hcases with ⟨ha, hn⟩ | ⟨ha, hn⟩
    · left
      have hN0 : N = ∅ := Finset.card_eq_zero.mp hn
      apply rowcase S Aᶜ
      · rw [Finset.card_compl, ha]; rfl
      · intro p hp
        rw [Finset.mem_compl]
        intro hpA
        have := hcov p hp hpA
        rw [hN0] at this
        exact absurd this (Finset.notMem_empty _)
      · exact h
    · right
      have hAu : A = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [ha]; rfl
      apply colcase S N hn
      · intro p hp
        exact hcov p hp (by rw [hAu]; exact Finset.mem_univ _)
      · exact h

end Perm5
