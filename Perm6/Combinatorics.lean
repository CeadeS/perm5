/-
Combinatorics on the 6×6 grid: sets of at least 23 cells without a matching of size 5.
-/
import PermN.Matching

open Finset PermN

namespace Perm6

/-- Pattern: the first four rows without the cell `(0,5)`. -/
def PR6 (p : Cell 6) : Prop := p.1.val < 4 ∧ ¬(p.1 = 0 ∧ p.2 = 5)
/-- Sub-pattern used for the rank-6 witness. -/
def PR6s (p : Cell 6) : Prop :=
  (p.1 = 3 ∧ p.2 = 5) ∨ (p.1.val < 3 ∧ p.2.val < 5 ∧ ¬(p.1 = 0 ∧ p.2 = 4))

instance : DecidablePred PR6 := fun p => by unfold PR6; infer_instance
instance : DecidablePred PR6s := fun p => by unfold PR6s; infer_instance

theorem PR6s_sub : ∀ p : Cell 6, PR6s p → PR6 p := by decide

/-- Four rows containing at least 23 cells of `S`. -/
theorem rowcase23 (S : Finset (Cell 6)) (R : Finset (Fin 6)) (hR : R.card = 4)
    (hsub : ∀ p ∈ S, p.1 ∈ R) (h23 : 23 ≤ S.card) : Emb PR6 S := by
  classical
  set Full : Finset (Cell 6) := R ×ˢ (Finset.univ : Finset (Fin 6)) with hFull
  have hSF : S ⊆ Full := fun p hp =>
    Finset.mem_product.mpr ⟨hsub p hp, Finset.mem_univ _⟩
  have hcardF : Full.card = 24 := by
    rw [hFull, Finset.card_product, hR, Finset.card_univ, Fintype.card_fin]
  have hmiss : (Full \ S).card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset hSF]; omega
  obtain ⟨x, hx⟩ := Finset.card_le_one_iff_subset_singleton.mp hmiss
  obtain ⟨ρ, hρR, hρx, -⟩ := rows_two R x.1 x.1 0 1 (by rw [hR]; decide) (by rw [hR]; decide)
    (by decide)
  have hρR' : ∀ i : Fin 6, i.val < 4 → ρ i ∈ R := fun i hi => hρR i (by rw [hR]; exact hi)
  refine ⟨ρ, Equiv.swap 5 x.2, ?_⟩
  rintro ⟨i, j⟩ ⟨hi, hij⟩
  simp only at hi hij ⊢
  by_contra hnot
  have hmem : (ρ i, Equiv.swap 5 x.2 j) ∈ Full \ S :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨hρR' i hi, Finset.mem_univ _⟩, hnot⟩
  have hxeq := Finset.mem_singleton.mp (hx hmem)
  have h1 : ρ i = x.1 := congrArg Prod.fst hxeq
  have h2 : Equiv.swap 5 x.2 j = x.2 := congrArg Prod.snd hxeq
  have hxR : x.1 ∈ R := h1 ▸ hρR' i hi
  have hi0 : i = 0 := ρ.injective (h1.trans (hρx hxR).symm)
  have hj : j = 5 :=
    (Equiv.swap 5 x.2).injective (h2.trans (Equiv.swap_apply_left _ _).symm)
  exact hij ⟨hi0, hj⟩

/-- At least 23 cells: a 5-matching, or at most 24 cells in four lines. -/
theorem emb23 (S : Finset (Cell 6)) (h : 23 ≤ S.card) :
    Emb (Pdiag 5) S ∨ (S.card ≤ 24 ∧ (Emb PR6 S ∨ Emb (PT PR6) S)) := by
  classical
  by_cases h25 : 24 < S.card
  · exact Or.inl (emb_diag S 5 (by norm_num) (by omega))
  rcases matching_or_cover S 5 (by norm_num) with ⟨f, hfS, hrow, hcol⟩ | ⟨A, N, hcov, hAN⟩
  · left
    obtain ⟨ρ, hρ⟩ := perm_of_inj_fin (n := 6) (r := 5) (by norm_num) (fun k => (f k).1) hrow
    obtain ⟨γ, hγ⟩ := perm_of_inj_fin (n := 6) (r := 5) (by norm_num) (fun k => (f k).2) hcol
    refine ⟨ρ, γ, ?_⟩
    rintro ⟨i, j⟩ ⟨hij, hi⟩
    simp only at hij hi
    have e1 : i = Fin.castLE (by norm_num : 5 ≤ 6) ⟨i.val, hi⟩ := Fin.ext rfl
    have e2 : j = Fin.castLE (by norm_num : 5 ≤ 6) ⟨i.val, hi⟩ := Fin.ext hij.symm
    have : (ρ i, γ j) = f ⟨i.val, hi⟩ := by
      conv_lhs => rw [e1, e2, hρ, hγ]
    rw [this]
    exact hfS _
  · right
    refine ⟨by omega, ?_⟩
    have hc := card_le_of_cover S A N hcov
    have hA : A.card ≤ 6 := by simpa using Finset.card_le_univ A
    have hN : N.card ≤ 6 := by simpa using Finset.card_le_univ N
    have hcases : (A.card = 2 ∧ N.card = 0) ∨ (A.card = 6 ∧ N.card = 4) := by
      generalize A.card = a at *
      generalize N.card = n at *
      interval_cases a <;> interval_cases n <;> omega
    rcases hcases with ⟨ha, hn⟩ | ⟨ha, hn⟩
    · left
      have hN0 : N = ∅ := Finset.card_eq_zero.mp hn
      apply rowcase23 S Aᶜ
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
      apply emb_transpose
      apply rowcase23 _ N hn
      · intro p hp
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        exact hcov q hq (by rw [hAu]; exact Finset.mem_univ _)
      · rw [card_image_swap]; exact h

end Perm6
