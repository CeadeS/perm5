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

/-! ### Patterns for the bound 23 -/

/-- Pattern: the cells `(0,0), (1,1)` and `(2,2), …, (2,5)`. -/
def PF34 (p : Cell 6) : Prop := p = (0, 0) ∨ p = (1, 1) ∨ (p.1 = 2 ∧ 2 ≤ p.2.val)
/-- Pattern of rank 6: a matching of size 4 and two more cells in the first row. -/
def MK61 (p : Cell 6) : Prop :=
  p = (0, 0) ∨ p = (1, 1) ∨ p = (2, 2) ∨ p = (3, 3) ∨ p = (0, 4) ∨ p = (0, 5)
/-- Pattern of rank 8 inside `PR6`. -/
def R8 (p : Cell 6) : Prop :=
  p = (0, 0) ∨ p = (1, 1) ∨ p = (2, 2) ∨ p = (3, 5) ∨ p = (2, 3) ∨ p = (2, 4) ∨ p = (3, 3)
    ∨ p = (3, 4)

instance : DecidablePred PF34 := fun p => by unfold PF34; infer_instance
instance : DecidablePred MK61 := fun p => by unfold MK61; infer_instance
instance : DecidablePred R8 := fun p => by unfold R8; infer_instance

theorem R8_sub : ∀ p : Cell 6, R8 p → PR6 p := by decide

theorem PF34_row : ∀ p : Cell 6, PF34 p → p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 2 := by decide

theorem inj4 {i0 i1 i2 i3 : Fin 6} (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h03 : i0 ≠ i3)
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3) :
    Function.Injective (![i0, i1, i2, i3] : Fin 4 → Fin 6) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

theorem inj3 {i0 i1 i2 : Fin 6} (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2) :
    Function.Injective (![i0, i1, i2] : Fin 3 → Fin 6) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

/-- Building an embedding of `MK61`. -/
theorem mk61_of (S : Finset (Cell 6)) (i0 i1 i2 i3 c1 c2 c3 : Fin 6)
    (hrows : Function.Injective (![i0, i1, i2, i3] : Fin 4 → Fin 6))
    (hcols : Function.Injective (![c1, c2, c3] : Fin 3 → Fin 6))
    (h1 : (i1, c1) ∈ S) (h2 : (i2, c2) ∈ S) (h3 : (i3, c3) ∈ S)
    (h0 : ∀ c, (i0, c) ∈ S) : Emb MK61 S := by
  obtain ⟨ρ, hρ⟩ := Equiv.Perm.exists_extending_pair (![0, 1, 2, 3] : Fin 4 → Fin 6)
    ![i0, i1, i2, i3] (by decide) hrows
  obtain ⟨γ, hγ⟩ := Equiv.Perm.exists_extending_pair (![1, 2, 3] : Fin 3 → Fin 6) ![c1, c2, c3]
    (by decide) hcols
  have r0 : ρ 0 = i0 := hρ 0
  have r1 : ρ 1 = i1 := hρ 1
  have r2 : ρ 2 = i2 := hρ 2
  have r3 : ρ 3 = i3 := hρ 3
  have g1 : γ 1 = c1 := hγ 0
  have g2 : γ 2 = c2 := hγ 1
  have g3 : γ 3 = c3 := hγ 2
  refine ⟨ρ, γ, ?_⟩
  rintro p (rfl | rfl | rfl | rfl | rfl | rfl)
  · show (ρ 0, γ 0) ∈ S
    rw [r0]; exact h0 _
  · show (ρ 1, γ 1) ∈ S
    rw [r1, g1]; exact h1
  · show (ρ 2, γ 2) ∈ S
    rw [r2, g2]; exact h2
  · show (ρ 3, γ 3) ∈ S
    rw [r3, g3]; exact h3
  · show (ρ 0, γ 4) ∈ S
    rw [r0]; exact h0 _
  · show (ρ 0, γ 5) ∈ S
    rw [r0]; exact h0 _

/-- Four rows containing at least 21 cells of `S`. -/
theorem rowcase21 (S : Finset (Cell 6)) (R : Finset (Fin 6)) (hR : R.card = 4)
    (hsub : ∀ p ∈ S, p.1 ∈ R) (h21 : 21 ≤ S.card) : Emb MK61 S := by
  classical
  have hsum := card_eq_sum_colset S R hsub
  have hle : ∀ r, (colset S r).card ≤ 6 := fun r => card_colset_le S r
  obtain ⟨i0, hi0, h6⟩ : ∃ i0 ∈ R, 6 ≤ (colset S i0).card := by
    by_contra hno
    push Not at hno
    have : ∑ r ∈ R, (colset S r).card ≤ ∑ _r ∈ R, 5 :=
      Finset.sum_le_sum fun r hr => by have := hno r hr; omega
    simp only [Finset.sum_const, hR, smul_eq_mul] at this
    omega
  have hall : ∀ c, (i0, c) ∈ S := full_of_card S i0 (le_antisymm (hle i0) h6)
  obtain ⟨i1, i2, i3, h12, h13, h23, htri⟩ := Finset.card_eq_three.mp
    (show (R.erase i0).card = 3 by rw [Finset.card_erase_of_mem hi0, hR])
  have hm1 : i1 ∈ R.erase i0 := by rw [htri]; simp
  have hm2 : i2 ∈ R.erase i0 := by rw [htri]; simp
  have hm3 : i3 ∈ R.erase i0 := by rw [htri]; simp
  have h01 : i0 ≠ i1 := (Finset.mem_erase.mp hm1).1.symm
  have h02 : i0 ≠ i2 := (Finset.mem_erase.mp hm2).1.symm
  have h03 : i0 ≠ i3 := (Finset.mem_erase.mp hm3).1.symm
  have hsum4 : S.card = (colset S i0).card + ((colset S i1).card + ((colset S i2).card
      + (colset S i3).card)) := by
    rw [hsum, ← Finset.add_sum_erase R _ hi0, htri,
      Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
  have l0 := hle i0
  have l1 := hle i1
  have l2 := hle i2
  have l3 := hle i3
  obtain ⟨c1, hc1, -⟩ := exists_col S i1 ∅ (by rw [Finset.card_empty]; omega)
  obtain ⟨c2, hc2, hne2⟩ := exists_col S i2 {c1} (by rw [Finset.card_singleton]; omega)
  obtain ⟨c3, hc3, hne3⟩ := exists_col S i3 {c1, c2}
    (by have := Finset.card_le_two (a := c1) (b := c2); omega)
  have e12 : c1 ≠ c2 := fun h => hne2 (by rw [h]; exact Finset.mem_singleton_self _)
  have e13 : c1 ≠ c3 := fun h => hne3 (by rw [h]; simp)
  have e23 : c2 ≠ c3 := fun h => hne3 (by rw [h]; simp)
  exact mk61_of S i0 i1 i2 i3 c1 c2 c3 (inj4 h01 h02 h03 h12 h13 h23) (inj3 e12 e13 e23)
    hc1 hc2 hc3 hall

theorem cols2 : ∀ c0 : Fin 6, ∃ c1 c2 : Fin 6, c1 ≠ c2 ∧ c1 ≠ c0 ∧ c2 ≠ c0 := by decide

/-- Three rows and one column containing 21 cells of `S`. -/
theorem Kcase21 (S : Finset (Cell 6)) (A N : Finset (Fin 6)) (hA : A.card = 3) (hN : N.card = 1)
    (hcov : ∀ p ∈ S, p.1 ∈ A → p.2 ∈ N) (h21 : 21 ≤ S.card) : Emb MK61 S := by
  classical
  obtain ⟨c0, hc0⟩ := Finset.card_eq_one.mp hN
  set T : Finset (Cell 6) := A ×ˢ N ∪ Aᶜ ×ˢ (Finset.univ : Finset (Fin 6)) with hT
  have hST : S ⊆ T := by
    intro p hp
    by_cases hpA : p.1 ∈ A
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hpA, hcov p hp hpA⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_product.mpr ⟨Finset.mem_compl.mpr hpA, Finset.mem_univ _⟩)
  have hAc : Aᶜ.card = 3 := by rw [Finset.card_compl, hA]; rfl
  have hTc : T.card ≤ S.card := by
    have h2 : T.card ≤ (A ×ˢ N).card + (Aᶜ ×ˢ (Finset.univ : Finset (Fin 6))).card :=
      Finset.card_union_le _ _
    rw [Finset.card_product, Finset.card_product, hA, hN, hAc, Finset.card_univ,
      Fintype.card_fin] at h2
    omega
  have hS : S = T := Finset.eq_of_subset_of_card_le hST hTc
  obtain ⟨i0, i1, i2, h01, h02, h12, htri⟩ := Finset.card_eq_three.mp hAc
  have m0 : i0 ∉ A := by
    have : i0 ∈ Aᶜ := by rw [htri]; simp
    exact Finset.mem_compl.mp this
  have m1 : i1 ∉ A := by
    have : i1 ∈ Aᶜ := by rw [htri]; simp
    exact Finset.mem_compl.mp this
  have m2 : i2 ∉ A := by
    have : i2 ∈ Aᶜ := by rw [htri]; simp
    exact Finset.mem_compl.mp this
  obtain ⟨i3, hi3⟩ : ∃ i3, i3 ∈ A := Finset.card_pos.mp (by rw [hA]; norm_num)
  have hfull : ∀ (r c : Fin 6), r ∉ A → (r, c) ∈ S := fun r c hr => by
    rw [hS]
    exact Finset.mem_union_right _
      (Finset.mem_product.mpr ⟨Finset.mem_compl.mpr hr, Finset.mem_univ _⟩)
  obtain ⟨c1, c2, e12, e10, e20⟩ := cols2 c0
  have h3 : (i3, c0) ∈ S := by
    rw [hS]
    exact Finset.mem_union_left _
      (Finset.mem_product.mpr ⟨hi3, by rw [hc0]; exact Finset.mem_singleton_self _⟩)
  exact mk61_of S i0 i1 i2 i3 c1 c2 c0
    (inj4 h01 h02 (fun h => m0 (h ▸ hi3)) h12 (fun h => m1 (h ▸ hi3)) (fun h => m2 (h ▸ hi3)))
    (inj3 e12 e10 e20) (hfull _ _ m1) (hfull _ _ m2) h3 (fun c => hfull _ _ m0)

/-- At least 21 cells: a 5-matching or the pattern `MK61` (or its transpose). -/
theorem emb21 (S : Finset (Cell 6)) (h : 21 ≤ S.card) :
    Emb (Pdiag 5) S ∨ Emb MK61 S ∨ Emb (PT MK61) S := by
  classical
  rcases emb_diag_or_cover S 5 (by norm_num) with h5 | ⟨A, N, hcov, hAN⟩
  · exact Or.inl h5
  · right
    have hc := card_le_of_cover S A N hcov
    have hA : A.card ≤ 6 := by simpa using Finset.card_le_univ A
    have hN : N.card ≤ 6 := by simpa using Finset.card_le_univ N
    have hcases : (A.card = 2 ∧ N.card = 0) ∨ (A.card = 6 ∧ N.card = 4) ∨
        (A.card = 3 ∧ N.card = 1) ∨ (A.card = 5 ∧ N.card = 3) := by
      generalize A.card = a at *
      generalize N.card = n at *
      interval_cases a <;> interval_cases n <;> omega
    rcases hcases with ⟨ha, hn⟩ | ⟨ha, hn⟩ | ⟨ha, hn⟩ | ⟨ha, hn⟩
    · left
      have hN0 : N = ∅ := Finset.card_eq_zero.mp hn
      apply rowcase21 S Aᶜ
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
      apply rowcase21 _ N hn
      · intro p hp
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        exact hcov q hq (by rw [hAu]; exact Finset.mem_univ _)
      · rw [card_image_swap]; exact h
    · left
      exact Kcase21 S A N ha hn hcov h
    · right
      apply emb_transpose
      apply Kcase21 _ Nᶜ Aᶜ
      · rw [Finset.card_compl, hn]; rfl
      · rw [Finset.card_compl, ha]; rfl
      · intro p hp hpN
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        simp only [Prod.fst_swap, Prod.snd_swap, Finset.mem_compl] at hpN ⊢
        intro hqA
        exact hpN (hcov q hq hqA)
      · rw [card_image_swap]; exact h

/-- Three rows containing 18 cells of `S`. -/
theorem threerows (S : Finset (Cell 6)) (R : Finset (Fin 6)) (hR : R.card = 3)
    (hsub : ∀ p ∈ S, p.1 ∈ R) (h18 : 18 ≤ S.card) : Emb PF34 S := by
  classical
  have hSF : S ⊆ R ×ˢ (Finset.univ : Finset (Fin 6)) := fun p hp =>
    Finset.mem_product.mpr ⟨hsub p hp, Finset.mem_univ _⟩
  have hcard : (R ×ˢ (Finset.univ : Finset (Fin 6))).card ≤ S.card := by
    rw [Finset.card_product, hR, Finset.card_univ, Fintype.card_fin]; exact h18
  have hS : S = R ×ˢ (Finset.univ : Finset (Fin 6)) := Finset.eq_of_subset_of_card_le hSF hcard
  obtain ⟨r0, r1, r2, h01, h02, h12, htri⟩ := Finset.card_eq_three.mp hR
  obtain ⟨ρ, hρ⟩ := Equiv.Perm.exists_extending_pair (![0, 1, 2] : Fin 3 → Fin 6) ![r0, r1, r2]
    (by decide) (inj3 h01 h02 h12)
  have e0 : ρ 0 = r0 := hρ 0
  have e1 : ρ 1 = r1 := hρ 1
  have e2 : ρ 2 = r2 := hρ 2
  refine ⟨ρ, 1, ?_⟩
  intro p hp
  rw [hS, Finset.mem_product]
  refine ⟨?_, Finset.mem_univ _⟩
  rcases PF34_row p hp with h | h | h
  · rw [h, e0, htri]; simp
  · rw [h, e1, htri]; simp
  · rw [h, e2, htri]; simp

/-- At least 18 cells without a 4-matching: three rows or three columns. -/
theorem emb18 (S : Finset (Cell 6)) (h : 18 ≤ S.card) (hno : ¬Emb (Pdiag 4) S) :
    S.card ≤ 18 ∧ (Emb PF34 S ∨ Emb (PT PF34) S) := by
  classical
  rcases emb_diag_or_cover S 4 (by norm_num) with h4 | ⟨A, N, hcov, hAN⟩
  · exact absurd h4 hno
  · have hc := card_le_of_cover S A N hcov
    have hA : A.card ≤ 6 := by simpa using Finset.card_le_univ A
    have hN : N.card ≤ 6 := by simpa using Finset.card_le_univ N
    have hcases : (A.card = 3 ∧ N.card = 0) ∨ (A.card = 6 ∧ N.card = 3) := by
      generalize A.card = a at *
      generalize N.card = n at *
      interval_cases a <;> interval_cases n <;> omega
    have hle : S.card ≤ 18 := by
      rcases hcases with ⟨ha, hn⟩ | ⟨ha, hn⟩ <;> rw [ha, hn] at hc <;> omega
    refine ⟨hle, ?_⟩
    rcases hcases with ⟨ha, hn⟩ | ⟨ha, hn⟩
    · left
      have hN0 : N = ∅ := Finset.card_eq_zero.mp hn
      apply threerows S Aᶜ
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
      apply threerows _ N hn
      · intro p hp
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        exact hcov q hq (by rw [hAu]; exact Finset.mem_univ _)
      · rw [card_image_swap]; exact h

end Perm6
