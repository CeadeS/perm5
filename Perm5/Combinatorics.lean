/-
Combinatorics on the 5×5 grid: sets of at least 13 cells without a matching of size 4.
-/
import PermN.Matching

open Finset PermN

namespace Perm5

/-- Pattern: the first three rows without the cell `(0,4)`. -/
def PR (p : Cell 5) : Prop := p.1.val < 3 ∧ ¬(p.1 = 0 ∧ p.2 = 4)
/-- Pattern: the first three rows without the cells `(0,0), (0,4), (1,1)`. -/
def P8R (p : Cell 5) : Prop := p.1.val < 3 ∧ p ≠ (0, 0) ∧ p ≠ (0, 4) ∧ p ≠ (1, 1)
/-- Pattern: the first three rows without the cells `(0,3), (0,4), (1,4)`. -/
def P12 (p : Cell 5) : Prop := p.1.val < 3 ∧ p ≠ (0, 3) ∧ p ≠ (0, 4) ∧ p ≠ (1, 4)
/-- Pattern: the first two rows and the first column. -/
def PK (p : Cell 5) : Prop := p.1.val < 2 ∨ p.2 = 0

instance : DecidablePred PR := fun p => by unfold PR; infer_instance
instance : DecidablePred P8R := fun p => by unfold P8R; infer_instance
instance : DecidablePred P12 := fun p => by unfold P12; infer_instance
instance : DecidablePred PK := fun p => by unfold PK; infer_instance

theorem P8R_sub : ∀ p : Cell 5, P8R p → PR p := by decide

/-- Row and column permutations adapted to a set of three rows and two cells. -/
theorem row_perms (R : Finset (Fin 5)) (hR : R.card = 3) (x y : Cell 5) :
    ∃ ρ γ : Equiv.Perm (Fin 5), (∀ i : Fin 5, i.val < 3 → ρ i ∈ R) ∧
      (∀ i j : Fin 5, i.val < 3 → (ρ i, γ j) = x → i = 0 ∧ (j = 3 ∨ j = 4)) ∧
      (∀ i j : Fin 5, i.val < 3 → (ρ i, γ j) = y → (i = 0 ∨ i = 1) ∧ j = 4) := by
  obtain ⟨ρ, hρR, hρx, hρy⟩ := rows_two R x.1 y.1 0 1 (by rw [hR]; decide) (by rw [hR]; decide)
    (by decide)
  have hρR' : ∀ i : Fin 5, i.val < 3 → ρ i ∈ R := fun i hi => hρR i (by rw [hR]; exact hi)
  obtain ⟨γ, hγ4, hγ3⟩ : ∃ γ : Equiv.Perm (Fin 5), γ 4 = y.2 ∧ (x.2 ≠ y.2 → γ 3 = x.2) := by
    by_cases h : x.2 = y.2
    · exact ⟨Equiv.swap 4 y.2, Equiv.swap_apply_left _ _, fun hne => absurd h hne⟩
    · have hinj : Function.Injective (![y.2, x.2] : Fin 2 → Fin 5) := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all
      obtain ⟨γ, hγ⟩ := Equiv.Perm.exists_extending_pair (![4, 3] : Fin 2 → Fin 5) ![y.2, x.2]
        (by decide) hinj
      exact ⟨γ, hγ 0, fun _ => hγ 1⟩
  refine ⟨ρ, γ, hρR', ?_, ?_⟩
  · intro i j hi hxy
    have h1 : ρ i = x.1 := congrArg Prod.fst hxy
    have h2 : γ j = x.2 := congrArg Prod.snd hxy
    have hxR : x.1 ∈ R := h1 ▸ hρR' i hi
    refine ⟨ρ.injective (h1.trans (hρx hxR).symm), ?_⟩
    by_cases h : x.2 = y.2
    · exact Or.inr (γ.injective (h2.trans (h.trans hγ4.symm)))
    · exact Or.inl (γ.injective (h2.trans (hγ3 h).symm))
  · intro i j hi hxy
    have h1 : ρ i = y.1 := congrArg Prod.fst hxy
    have h2 : γ j = y.2 := congrArg Prod.snd hxy
    have hyR : y.1 ∈ R := h1 ▸ hρR' i hi
    refine ⟨?_, γ.injective (h2.trans hγ4.symm)⟩
    rcases hρy hyR with h | h
    · exact Or.inl (ρ.injective (h1.trans h.symm))
    · exact Or.inr (ρ.injective (h1.trans h.symm))

/-- Three rows containing at least 14 cells of `S`. -/
theorem rowcase14 (S : Finset (Cell 5)) (R : Finset (Fin 5)) (hR : R.card = 3)
    (hsub : ∀ p ∈ S, p.1 ∈ R) (h14 : 14 ≤ S.card) : Emb PR S := by
  classical
  set Full : Finset (Cell 5) := R ×ˢ (Finset.univ : Finset (Fin 5)) with hFull
  have hSF : S ⊆ Full := fun p hp =>
    Finset.mem_product.mpr ⟨hsub p hp, Finset.mem_univ _⟩
  have hcardF : Full.card = 15 := by
    rw [hFull, Finset.card_product, hR, Finset.card_univ, Fintype.card_fin]
  have hmiss : (Full \ S).card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset hSF]; omega
  obtain ⟨x, hx⟩ := Finset.card_le_one_iff_subset_singleton.mp hmiss
  obtain ⟨ρ, γ, hρR, hρx, hρy⟩ := row_perms R hR x x
  refine ⟨ρ, γ, ?_⟩
  rintro ⟨i, j⟩ ⟨hi, hij⟩
  simp only at hi hij ⊢
  by_contra hnot
  have hmem : (ρ i, γ j) ∈ Full \ S :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨hρR i hi, Finset.mem_univ _⟩, hnot⟩
  have hxeq := Finset.mem_singleton.mp (hx hmem)
  exact hij ⟨(hρx i j hi hxeq).1, (hρy i j hi hxeq).2⟩

/-- Three rows containing at least 13 cells of `S`. -/
theorem rowcase13 (S : Finset (Cell 5)) (R : Finset (Fin 5)) (hR : R.card = 3)
    (hsub : ∀ p ∈ S, p.1 ∈ R) (h13 : 13 ≤ S.card) : Emb P12 S := by
  classical
  set Full : Finset (Cell 5) := R ×ˢ (Finset.univ : Finset (Fin 5)) with hFull
  have hSF : S ⊆ Full := fun p hp =>
    Finset.mem_product.mpr ⟨hsub p hp, Finset.mem_univ _⟩
  have hcardF : Full.card = 15 := by
    rw [hFull, Finset.card_product, hR, Finset.card_univ, Fintype.card_fin]
  have hmiss : (Full \ S).card ≤ 2 := by
    rw [Finset.card_sdiff_of_subset hSF]; omega
  obtain ⟨x, y, hxy⟩ : ∃ x y : Cell 5, ∀ q ∈ Full \ S, q = x ∨ q = y := by
    by_cases hne : (Full \ S).Nonempty
    · obtain ⟨x, hx⟩ := hne
      have h1 : ((Full \ S).erase x).card ≤ 1 := by
        rw [Finset.card_erase_of_mem hx]; omega
      obtain ⟨y, hy⟩ := Finset.card_le_one_iff_subset_singleton.mp h1
      refine ⟨x, y, fun q hq => ?_⟩
      by_cases hqx : q = x
      · exact Or.inl hqx
      · exact Or.inr (Finset.mem_singleton.mp (hy (Finset.mem_erase.mpr ⟨hqx, hq⟩)))
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨(0, 0), (0, 0), fun q hq => by rw [hne] at hq; exact absurd hq (Finset.notMem_empty _)⟩
  obtain ⟨ρ, γ, hρR, hρx, hρy⟩ := row_perms R hR x y
  refine ⟨ρ, γ, ?_⟩
  rintro ⟨i, j⟩ ⟨hi, h03, h04, h14⟩
  simp only at hi ⊢
  by_contra hnot
  have hmem : (ρ i, γ j) ∈ Full \ S :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨hρR i hi, Finset.mem_univ _⟩, hnot⟩
  rcases hxy _ hmem with h | h
  · obtain ⟨hi0, hj | hj⟩ := hρx i j hi h
    · exact h03 (by rw [hi0, hj])
    · exact h04 (by rw [hi0, hj])
  · obtain ⟨hi0 | hi1, hj⟩ := hρy i j hi h
    · exact h04 (by rw [hi0, hj])
    · exact h14 (by rw [hi1, hj])

/-- Two full rows and three rows meeting one column: exactly `K_{2,5} ∪ K_{5,1}`. -/
theorem Kcase (S : Finset (Cell 5)) (A N : Finset (Fin 5)) (hA : A.card = 3) (hN : N.card = 1)
    (hcov : ∀ p ∈ S, p.1 ∈ A → p.2 ∈ N) (h13 : 13 ≤ S.card) : Emb PK S := by
  classical
  set T : Finset (Cell 5) := A ×ˢ N ∪ Aᶜ ×ˢ (Finset.univ : Finset (Fin 5)) with hT
  have hsub : S ⊆ T := by
    intro p hp
    by_cases hpA : p.1 ∈ A
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hpA, hcov p hp hpA⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_product.mpr ⟨Finset.mem_compl.mpr hpA, Finset.mem_univ _⟩)
  have hAc : Aᶜ.card = 2 := by rw [Finset.card_compl, hA]; rfl
  have hTc : T.card ≤ S.card := by
    have h2 : T.card ≤ (A ×ˢ N).card + (Aᶜ ×ˢ (Finset.univ : Finset (Fin 5))).card :=
      Finset.card_union_le _ _
    rw [Finset.card_product, Finset.card_product, hA, hN, hAc, Finset.card_univ,
      Fintype.card_fin] at h2
    omega
  have hST : S = T := Finset.eq_of_subset_of_card_le hsub hTc
  obtain ⟨ρ, hρR, -, -⟩ := rows_two Aᶜ 0 0 0 1 (by rw [hAc]; decide) (by rw [hAc]; decide)
    (by decide)
  obtain ⟨n0, hn0⟩ := Finset.card_eq_one.mp hN
  refine ⟨ρ, Equiv.swap 0 n0, ?_⟩
  rintro ⟨i, j⟩ hp
  rw [hST]
  simp only at hp ⊢
  rcases hp with hi | hj
  · exact Finset.mem_union_right _ (Finset.mem_product.mpr
      ⟨hρR i (by rw [hAc]; exact hi), Finset.mem_univ _⟩)
  · simp only at hj
    rw [hj, Equiv.swap_apply_left]
    by_cases hρA : ρ i ∈ A
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hρA, by rw [hn0]; simp⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_product.mpr ⟨Finset.mem_compl.mpr hρA, Finset.mem_univ _⟩)

/-- At least 14 cells: a 4-matching, or at most 15 cells in three lines. -/
theorem emb14 (S : Finset (Cell 5)) (h : 14 ≤ S.card) :
    Emb (Pdiag 4) S ∨ (S.card ≤ 15 ∧ (Emb PR S ∨ Emb (PT PR) S)) := by
  classical
  by_cases h16 : 15 < S.card
  · exact Or.inl (emb_diag S 4 (by norm_num) (by omega))
  rcases matching_or_cover S 4 (by norm_num) with ⟨f, hfS, hrow, hcol⟩ | ⟨A, N, hcov, hAN⟩
  · left
    obtain ⟨ρ, hρ⟩ := perm_of_inj_fin (n := 5) (r := 4) (by norm_num) (fun k => (f k).1) hrow
    obtain ⟨γ, hγ⟩ := perm_of_inj_fin (n := 5) (r := 4) (by norm_num) (fun k => (f k).2) hcol
    refine ⟨ρ, γ, ?_⟩
    rintro ⟨i, j⟩ ⟨hij, hi⟩
    simp only at hij hi
    have e1 : i = Fin.castLE (by norm_num : 4 ≤ 5) ⟨i.val, hi⟩ := Fin.ext rfl
    have e2 : j = Fin.castLE (by norm_num : 4 ≤ 5) ⟨i.val, hi⟩ := Fin.ext hij.symm
    have : (ρ i, γ j) = f ⟨i.val, hi⟩ := by
      conv_lhs => rw [e1, e2, hρ, hγ]
    rw [this]
    exact hfS _
  · right
    refine ⟨by omega, ?_⟩
    have hc := card_le_of_cover S A N hcov
    have hA : A.card ≤ 5 := by simpa using Finset.card_le_univ A
    have hN : N.card ≤ 5 := by simpa using Finset.card_le_univ N
    have hcases : (A.card = 2 ∧ N.card = 0) ∨ (A.card = 5 ∧ N.card = 3) := by
      generalize A.card = a at *
      generalize N.card = n at *
      interval_cases a <;> interval_cases n <;> omega
    rcases hcases with ⟨ha, hn⟩ | ⟨ha, hn⟩
    · left
      have hN0 : N = ∅ := Finset.card_eq_zero.mp hn
      apply rowcase14 S Aᶜ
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
      apply rowcase14 _ N hn
      · intro p hp
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        exact hcov q hq (by rw [hAu]; exact Finset.mem_univ _)
      · rw [card_image_swap]; exact h

/-- At least 13 cells: a 4-matching or one of four patterns. -/
theorem emb13 (S : Finset (Cell 5)) (h : 13 ≤ S.card) :
    Emb (Pdiag 4) S ∨ Emb P12 S ∨ Emb (PT P12) S ∨ Emb PK S ∨ Emb (PT PK) S := by
  classical
  rcases matching_or_cover S 4 (by norm_num) with ⟨f, hfS, hrow, hcol⟩ | ⟨A, N, hcov, hAN⟩
  · left
    obtain ⟨ρ, hρ⟩ := perm_of_inj_fin (n := 5) (r := 4) (by norm_num) (fun k => (f k).1) hrow
    obtain ⟨γ, hγ⟩ := perm_of_inj_fin (n := 5) (r := 4) (by norm_num) (fun k => (f k).2) hcol
    refine ⟨ρ, γ, ?_⟩
    rintro ⟨i, j⟩ ⟨hij, hi⟩
    simp only at hij hi
    have e1 : i = Fin.castLE (by norm_num : 4 ≤ 5) ⟨i.val, hi⟩ := Fin.ext rfl
    have e2 : j = Fin.castLE (by norm_num : 4 ≤ 5) ⟨i.val, hi⟩ := Fin.ext hij.symm
    have : (ρ i, γ j) = f ⟨i.val, hi⟩ := by
      conv_lhs => rw [e1, e2, hρ, hγ]
    rw [this]
    exact hfS _
  · right
    have hc := card_le_of_cover S A N hcov
    have hA : A.card ≤ 5 := by simpa using Finset.card_le_univ A
    have hN : N.card ≤ 5 := by simpa using Finset.card_le_univ N
    have hcases : (A.card = 2 ∧ N.card = 0) ∨ (A.card = 5 ∧ N.card = 3) ∨
        (A.card = 3 ∧ N.card = 1) ∨ (A.card = 4 ∧ N.card = 2) := by
      generalize A.card = a at *
      generalize N.card = n at *
      interval_cases a <;> interval_cases n <;> omega
    rcases hcases with ⟨ha, hn⟩ | ⟨ha, hn⟩ | ⟨ha, hn⟩ | ⟨ha, hn⟩
    · left
      have hN0 : N = ∅ := Finset.card_eq_zero.mp hn
      apply rowcase13 S Aᶜ
      · rw [Finset.card_compl, ha]; rfl
      · intro p hp
        rw [Finset.mem_compl]
        intro hpA
        have := hcov p hp hpA
        rw [hN0] at this
        exact absurd this (Finset.notMem_empty _)
      · exact h
    · right; left
      have hAu : A = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [ha]; rfl
      apply emb_transpose
      apply rowcase13 _ N hn
      · intro p hp
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        exact hcov q hq (by rw [hAu]; exact Finset.mem_univ _)
      · rw [card_image_swap]; exact h
    · right; right; left
      exact Kcase S A N ha hn hcov h
    · right; right; right
      apply emb_transpose
      apply Kcase _ Nᶜ Aᶜ
      · rw [Finset.card_compl, hn]; rfl
      · rw [Finset.card_compl, ha]; rfl
      · intro p hp hpN
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        simp only [Prod.fst_swap, Prod.snd_swap, Finset.mem_compl] at hpN ⊢
        intro hqA
        exact hpN (hcov q hq hqA)
      · rw [card_image_swap]; exact h

end Perm5
