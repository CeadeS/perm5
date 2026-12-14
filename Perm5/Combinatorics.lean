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

/-! ### Patterns for the bound 20 -/

/-- Pattern: the cell `(0,0)` and the cells `(1,1), …, (1,4)`. -/
def PF34 (p : Cell 5) : Prop := p = (0, 0) ∨ (p.1 = 1 ∧ 1 ≤ p.2.val)
/-- Pattern: the cells `(i,i)` and `(i,3)` for `i < 3`. -/
def Pz6 (p : Cell 5) : Prop := (p.1 = p.2 ∧ p.1.val < 3) ∨ (p.1.val < 3 ∧ p.2 = 3)
/-- Pattern of rank 6: a matching of size 3 and two more cells in the first row. -/
def MK51 (p : Cell 5) : Prop := p = (0, 0) ∨ p = (1, 1) ∨ p = (2, 2) ∨ p = (0, 3) ∨ p = (0, 4)
/-- Pattern of rank 6: two rows without the last column, and the first column. -/
def PKs (p : Cell 5) : Prop := (p.1.val < 2 ∧ p.2.val < 4) ∨ p.2 = 0
/-- Pattern of rank 10 inside `PR`. -/
def R10 (p : Cell 5) : Prop :=
  p.1.val < 3 ∧ (p.2 = 2 ∨ p.2 = 3 ∨ p = (0, 0) ∨ p = (1, 1) ∨ p = (2, 4))
/-- Pattern of rank 8 inside `P12`. -/
def R8a (p : Cell 5) : Prop :=
  p = (0, 0) ∨ p = (1, 1) ∨ p = (2, 4) ∨ p = (1, 2) ∨ p = (1, 3) ∨ p = (2, 2) ∨ p = (2, 3)
/-- Pattern of rank 8 inside `PK`. -/
def R8k (p : Cell 5) : Prop :=
  p = (0, 1) ∨ p = (1, 2) ∨ p = (2, 0) ∨ p = (0, 3) ∨ p = (0, 4) ∨ p = (1, 3) ∨ p = (1, 4)

instance : DecidablePred PF34 := fun p => by unfold PF34; infer_instance
instance : DecidablePred Pz6 := fun p => by unfold Pz6; infer_instance
instance : DecidablePred MK51 := fun p => by unfold MK51; infer_instance
instance : DecidablePred PKs := fun p => by unfold PKs; infer_instance
instance : DecidablePred R10 := fun p => by unfold R10; infer_instance
instance : DecidablePred R8a := fun p => by unfold R8a; infer_instance
instance : DecidablePred R8k := fun p => by unfold R8k; infer_instance

theorem R10_sub : ∀ p : Cell 5, R10 p → PR p := by decide
theorem R8a_sub : ∀ p : Cell 5, R8a p → P12 p := by decide
theorem R8k_sub : ∀ p : Cell 5, R8k p → PK p := by decide

theorem Pz6_iff : ∀ p : Cell 5, Pz6 p ↔
    (p = (0, 0) ∨ p = (1, 1) ∨ p = (2, 2) ∨ p = (0, 3) ∨ p = (1, 3) ∨ p = (2, 3)) := by decide

theorem PF34_row : ∀ p : Cell 5, PF34 p → p.1 = 0 ∨ p.1 = 1 := by decide

theorem inj3 {i0 i1 i2 : Fin 5} (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2) :
    Function.Injective (![i0, i1, i2] : Fin 3 → Fin 5) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

theorem inj2 {c1 c2 : Fin 5} (h : c1 ≠ c2) :
    Function.Injective (![c1, c2] : Fin 2 → Fin 5) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

/-- Building an embedding of `MK51`. -/
theorem mk51_of (S : Finset (Cell 5)) (i0 i1 i2 c1 c2 : Fin 5) (h01 : i0 ≠ i1) (h02 : i0 ≠ i2)
    (h12 : i1 ≠ i2) (hc : c1 ≠ c2) (h1 : (i1, c1) ∈ S) (h2 : (i2, c2) ∈ S)
    (h0 : ∀ c, c ≠ c1 → c ≠ c2 → (i0, c) ∈ S) : Emb MK51 S := by
  obtain ⟨ρ, hρ⟩ := Equiv.Perm.exists_extending_pair (![0, 1, 2] : Fin 3 → Fin 5) ![i0, i1, i2]
    (by decide) (inj3 h01 h02 h12)
  obtain ⟨γ, hγ⟩ := Equiv.Perm.exists_extending_pair (![1, 2] : Fin 2 → Fin 5) ![c1, c2]
    (by decide) (inj2 hc)
  have r0 : ρ 0 = i0 := hρ 0
  have r1 : ρ 1 = i1 := hρ 1
  have r2 : ρ 2 = i2 := hρ 2
  have g1 : γ 1 = c1 := hγ 0
  have g2 : γ 2 = c2 := hγ 1
  have hg : ∀ j : Fin 5, j ≠ 1 → j ≠ 2 → (i0, γ j) ∈ S := fun j hj1 hj2 =>
    h0 _ (fun h => hj1 (γ.injective (h.trans g1.symm)))
      (fun h => hj2 (γ.injective (h.trans g2.symm)))
  refine ⟨ρ, γ, ?_⟩
  rintro p (rfl | rfl | rfl | rfl | rfl)
  · show (ρ 0, γ 0) ∈ S
    rw [r0]; exact hg 0 (by decide) (by decide)
  · show (ρ 1, γ 1) ∈ S
    rw [r1, g1]; exact h1
  · show (ρ 2, γ 2) ∈ S
    rw [r2, g2]; exact h2
  · show (ρ 0, γ 3) ∈ S
    rw [r0]; exact hg 3 (by decide) (by decide)
  · show (ρ 0, γ 4) ∈ S
    rw [r0]; exact hg 4 (by decide) (by decide)

/-- Building an embedding of `Pz6`. -/
theorem pz6_of (S : Finset (Cell 5)) (i0 i1 i2 f a0 a1 a2 : Fin 5) (h01 : i0 ≠ i1)
    (h02 : i0 ≠ i2) (h12 : i1 ≠ i2)
    (hcols : Function.Injective (![a0, a1, a2, f] : Fin 4 → Fin 5))
    (hf0 : (i0, f) ∈ S) (hf1 : (i1, f) ∈ S) (hf2 : (i2, f) ∈ S)
    (h0 : (i0, a0) ∈ S) (h1 : (i1, a1) ∈ S) (h2 : (i2, a2) ∈ S) : Emb Pz6 S := by
  obtain ⟨ρ, hρ⟩ := Equiv.Perm.exists_extending_pair (![0, 1, 2] : Fin 3 → Fin 5) ![i0, i1, i2]
    (by decide) (inj3 h01 h02 h12)
  obtain ⟨γ, hγ⟩ := Equiv.Perm.exists_extending_pair (![0, 1, 2, 3] : Fin 4 → Fin 5)
    ![a0, a1, a2, f] (by decide) hcols
  have r0 : ρ 0 = i0 := hρ 0
  have r1 : ρ 1 = i1 := hρ 1
  have r2 : ρ 2 = i2 := hρ 2
  have g0 : γ 0 = a0 := hγ 0
  have g1 : γ 1 = a1 := hγ 1
  have g2 : γ 2 = a2 := hγ 2
  have g3 : γ 3 = f := hγ 3
  refine ⟨ρ, γ, ?_⟩
  intro p hp
  rcases (Pz6_iff p).mp hp with rfl | rfl | rfl | rfl | rfl | rfl
  · show (ρ 0, γ 0) ∈ S
    rw [r0, g0]; exact h0
  · show (ρ 1, γ 1) ∈ S
    rw [r1, g1]; exact h1
  · show (ρ 2, γ 2) ∈ S
    rw [r2, g2]; exact h2
  · show (ρ 0, γ 3) ∈ S
    rw [r0, g3]; exact hf0
  · show (ρ 1, γ 3) ∈ S
    rw [r1, g3]; exact hf1
  · show (ρ 2, γ 3) ∈ S
    rw [r2, g3]; exact hf2

theorem cols4 : ∀ cs cx : Fin 5, ∃ f a b c : Fin 5,
    Function.Injective (![a, b, c, f] : Fin 4 → Fin 5) ∧ Function.Injective (![b, a, c, f] : Fin 4 → Fin 5)
      ∧ f ≠ cs ∧ a ≠ cs ∧ b ≠ cs ∧ c ≠ cs ∧ f ≠ cx ∧ b ≠ cx ∧ c ≠ cx := by
  decide

/-- Three rows containing at least 11 cells of `S`. -/
theorem rowcase11 (S : Finset (Cell 5)) (R : Finset (Fin 5)) (hR : R.card = 3)
    (hsub : ∀ p ∈ S, p.1 ∈ R) (h11 : 11 ≤ S.card) : Emb MK51 S ∨ Emb Pz6 S := by
  classical
  have hsum := card_eq_sum_colset S R hsub
  have hle : ∀ r, (colset S r).card ≤ 5 := fun r => card_colset_le S r
  obtain ⟨i0, hi0, h4⟩ : ∃ i0 ∈ R, 4 ≤ (colset S i0).card := by
    by_contra hno
    push Not at hno
    have : ∑ r ∈ R, (colset S r).card ≤ ∑ _r ∈ R, 3 :=
      Finset.sum_le_sum fun r hr => by have := hno r hr; omega
    simp only [Finset.sum_const, hR, smul_eq_mul] at this
    omega
  obtain ⟨i1, i2, h12, hpair⟩ := Finset.card_eq_two.mp
    (show (R.erase i0).card = 2 by rw [Finset.card_erase_of_mem hi0, hR])
  have hm1 : i1 ∈ R.erase i0 := by rw [hpair]; simp
  have hm2 : i2 ∈ R.erase i0 := by rw [hpair]; simp
  have h01 : i0 ≠ i1 := (Finset.mem_erase.mp hm1).1.symm
  have h02 : i0 ≠ i2 := (Finset.mem_erase.mp hm2).1.symm
  have hsum3 : S.card = (colset S i0).card + (colset S i1).card + (colset S i2).card := by
    rw [hsum, ← Finset.add_sum_erase R _ hi0, hpair, Finset.sum_pair h12]
    ring
  have hrow : ∀ p ∈ S, p.1 = i0 ∨ p.1 = i1 ∨ p.1 = i2 := by
    intro p hp
    by_cases h : p.1 = i0
    · exact Or.inl h
    · have : p.1 ∈ R.erase i0 := Finset.mem_erase.mpr ⟨h, hsub p hp⟩
      rw [hpair] at this
      simpa using Or.inr this
  obtain ⟨cs, hcs⟩ := exists_almost_full S i0 (by omega)
  have l0 := hle i0
  have l1 := hle i1
  have l2 := hle i2
  by_cases hfull : (i0, cs) ∈ S
  · have hall : ∀ c, (i0, c) ∈ S := fun c => by
      by_cases h : c = cs
      · rw [h]; exact hfull
      · exact hcs c h
    left
    by_cases hb : 2 ≤ (colset S i2).card
    · obtain ⟨c1, hc1, -⟩ := exists_col S i1 ∅ (by rw [Finset.card_empty]; have := hle i2; omega)
      obtain ⟨c2, hc2, hne⟩ := exists_col S i2 {c1} (by rw [Finset.card_singleton]; omega)
      exact mk51_of S i0 i1 i2 c1 c2 h01 h02 h12
        (fun h => hne (by rw [h]; exact Finset.mem_singleton_self _)) hc1 hc2
        (fun c _ _ => hall c)
    · obtain ⟨c2, hc2, -⟩ := exists_col S i2 ∅ (by rw [Finset.card_empty]; have := hle i1; omega)
      obtain ⟨c1, hc1, hne⟩ := exists_col S i1 {c2} (by rw [Finset.card_singleton]; omega)
      exact mk51_of S i0 i1 i2 c1 c2 h01 h02 h12
        (fun h => hne (by rw [h]; exact Finset.mem_singleton_self _)) hc1 hc2
        (fun c _ _ => hall c)
  · have h0le : (colset S i0).card ≤ 4 := by
      have hsubset : colset S i0 ⊆ Finset.univ.erase cs := by
        intro c hc
        refine Finset.mem_erase.mpr ⟨fun h => hfull ?_, Finset.mem_univ _⟩
        rw [← h]; exact mem_colset.mp hc
      have := Finset.card_le_card hsubset
      simpa using this
    by_cases h1s : (i1, cs) ∈ S
    · obtain ⟨c2, hc2, hne⟩ := exists_col S i2 {cs}
        (by rw [Finset.card_singleton]; have := hle i1; omega)
      left
      exact mk51_of S i0 i1 i2 cs c2 h01 h02 h12
        (fun h => hne (by rw [h]; exact Finset.mem_singleton_self _)) h1s hc2
        (fun c h _ => hcs c h)
    by_cases h2s : (i2, cs) ∈ S
    · obtain ⟨c1, hc1, hne⟩ := exists_col S i1 {cs}
        (by rw [Finset.card_singleton]; have := hle i2; omega)
      left
      exact mk51_of S i0 i2 i1 cs c1 h02 h01 h12.symm
        (fun h => hne (by rw [h]; exact Finset.mem_singleton_self _)) h2s hc1
        (fun c h _ => hcs c h)
    -- the column `cs` is empty
    right
    set Rs : Finset (Fin 5) := {i0, i1, i2} with hRs
    set T : Finset (Cell 5) := Rs ×ˢ (Finset.univ.erase cs) with hT
    have hST : S ⊆ T := by
      intro p hp
      have hc : p.2 ≠ cs := by
        intro h
        rcases hrow p hp with h' | h' | h'
        · exact hfull (by rw [← h', ← h]; exact hp)
        · exact h1s (by rw [← h', ← h]; exact hp)
        · exact h2s (by rw [← h', ← h]; exact hp)
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_erase.mpr ⟨hc, Finset.mem_univ _⟩⟩
      rcases hrow p hp with h' | h' | h' <;> simp [hRs, h']
    have hRsc : Rs.card = 3 := by
      rw [hRs, Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
    have hTc : T.card = 12 := by
      rw [hT, Finset.card_product, hRsc, Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp
    have hmiss : (T \ S).card ≤ 1 := by
      rw [Finset.card_sdiff_of_subset hST]; omega
    obtain ⟨x, hx⟩ := Finset.card_le_one_iff_subset_singleton.mp hmiss
    have hin : ∀ r c, r ∈ Rs → c ≠ cs → (r, c) ≠ x → (r, c) ∈ S := by
      intro r c hr hc hne
      by_contra hnot
      have : (r, c) ∈ T \ S := Finset.mem_sdiff.mpr
        ⟨Finset.mem_product.mpr ⟨hr, Finset.mem_erase.mpr ⟨hc, Finset.mem_univ _⟩⟩, hnot⟩
      exact hne (Finset.mem_singleton.mp (hx this))
    have m0 : i0 ∈ Rs := by simp [hRs]
    have m1 : i1 ∈ Rs := by simp [hRs]
    have m2 : i2 ∈ Rs := by simp [hRs]
    obtain ⟨f, a, b, c, hinj, hinj', hf, ha, hb, hc, hfx, hbx, hcx⟩ := cols4 cs x.2
    have ne2 : ∀ (r col : Fin 5), col ≠ x.2 → (r, col) ≠ x := fun r col h h' =>
      h (congrArg Prod.snd h')
    by_cases hx0 : x.1 = i0
    · have ne1 : ∀ (r col : Fin 5), r ≠ i0 → (r, col) ≠ x := fun r col h h' =>
        h ((congrArg Prod.fst h').trans hx0)
      exact pz6_of S i0 i1 i2 f b a c h01 h02 h12 hinj'
        (hin _ _ m0 hf (ne2 _ _ hfx)) (hin _ _ m1 hf (ne2 _ _ hfx)) (hin _ _ m2 hf (ne2 _ _ hfx))
        (hin _ _ m0 hb (ne2 _ _ hbx)) (hin _ _ m1 ha (ne1 _ _ h01.symm))
        (hin _ _ m2 hc (ne2 _ _ hcx))
    · have ne1 : ∀ col : Fin 5, (i0, col) ≠ x := fun col h' =>
        hx0 (congrArg Prod.fst h').symm
      exact pz6_of S i0 i1 i2 f a b c h01 h02 h12 hinj
        (hin _ _ m0 hf (ne2 _ _ hfx)) (hin _ _ m1 hf (ne2 _ _ hfx)) (hin _ _ m2 hf (ne2 _ _ hfx))
        (hin _ _ m0 ha (ne1 _)) (hin _ _ m1 hb (ne2 _ _ hbx))
        (hin _ _ m2 hc (ne2 _ _ hcx))

/-- Two rows and one column containing at least 11 cells of `S`. -/
theorem Kcase11 (S : Finset (Cell 5)) (A N : Finset (Fin 5)) (hA : A.card = 3) (hN : N.card = 1)
    (hcov : ∀ p ∈ S, p.1 ∈ A → p.2 ∈ N) (h11 : 11 ≤ S.card) : Emb MK51 S ∨ Emb PKs S := by
  classical
  obtain ⟨c0, hc0⟩ := Finset.card_eq_one.mp hN
  set T : Finset (Cell 5) := A ×ˢ N ∪ Aᶜ ×ˢ (Finset.univ : Finset (Fin 5)) with hT
  have hST : S ⊆ T := by
    intro p hp
    by_cases hpA : p.1 ∈ A
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hpA, hcov p hp hpA⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_product.mpr ⟨Finset.mem_compl.mpr hpA, Finset.mem_univ _⟩)
  have hAc : Aᶜ.card = 2 := by rw [Finset.card_compl, hA]; rfl
  have hTc : T.card ≤ 13 := by
    have h2 : T.card ≤ (A ×ˢ N).card + (Aᶜ ×ˢ (Finset.univ : Finset (Fin 5))).card :=
      Finset.card_union_le _ _
    rw [Finset.card_product, Finset.card_product, hA, hN, hAc, Finset.card_univ,
      Fintype.card_fin] at h2
    omega
  have hmiss : (T \ S).card ≤ 2 := by
    rw [Finset.card_sdiff_of_subset hST]; omega
  -- a cell of the column `c0` in a row of `A`
  obtain ⟨i2, hi2A, hi2⟩ : ∃ i2 ∈ A, (i2, c0) ∈ S := by
    by_contra hno
    push Not at hno
    have hsub : A ×ˢ N ⊆ T \ S := by
      intro p hp
      obtain ⟨hpA, hpN⟩ := Finset.mem_product.mp hp
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hp, fun hpS => ?_⟩
      rw [hc0, Finset.mem_singleton] at hpN
      exact hno p.1 hpA (by rw [← hpN]; exact hpS)
    have := Finset.card_le_card hsub
    rw [Finset.card_product, hA, hN] at this
    omega
  obtain ⟨r0, r1, hr01, hrr⟩ := Finset.card_eq_two.mp hAc
  have hr0 : r0 ∉ A := by
    have : r0 ∈ Aᶜ := by rw [hrr]; simp
    exact Finset.mem_compl.mp this
  have hr1 : r1 ∉ A := by
    have : r1 ∈ Aᶜ := by rw [hrr]; simp
    exact Finset.mem_compl.mp this
  have hle : ∀ r, (colset S r).card ≤ 5 := fun r => card_colset_le S r
  -- the rows `r0, r1` contain at least 8 cells
  have hcount : 8 ≤ (colset S r0).card + (colset S r1).card := by
    have h1 : S ⊆ (S.filter fun p => p.1 ∈ A) ∪ (S.filter fun p => p.1 ∉ A) := by
      intro p hp
      by_cases h : p.1 ∈ A
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩)
    have h2 : (S.filter fun p => p.1 ∈ A).card ≤ 3 := by
      have hsub : (S.filter fun p => p.1 ∈ A) ⊆ A ×ˢ N := by
        intro p hp
        obtain ⟨hpS, hpA⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_product.mpr ⟨hpA, hcov p hpS hpA⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_product, hA, hN] at this
      omega
    have h3 := card_eq_sum_colset (S.filter fun p => p.1 ∉ A) Aᶜ
      (fun p hp => Finset.mem_compl.mpr (Finset.mem_filter.mp hp).2)
    rw [hrr, Finset.sum_pair hr01] at h3
    have h4 : ∀ r, (colset (S.filter fun p => p.1 ∉ A) r).card ≤ (colset S r).card := by
      intro r
      apply Finset.card_le_card
      intro c hc
      exact mem_colset.mpr (Finset.mem_filter.mp (mem_colset.mp hc)).1
    have h5 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have h6 := h4 r0
    have h7 := h4 r1
    omega
  have hTmem : ∀ (r c : Fin 5), r ∉ A → (r, c) ∈ T := fun r c hr =>
    Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_compl.mpr hr, Finset.mem_univ _⟩)
  have hi2r0 : r0 ≠ i2 := fun h => hr0 (h ▸ hi2A)
  have hi2r1 : r1 ≠ i2 := fun h => hr1 (h ▸ hi2A)
  -- the core, for a row `i0` with at least 4 cells and the other row `i1`
  have core : ∀ i0 i1 : Fin 5, i0 ≠ i1 → i0 ∉ A → i1 ∉ A → i0 ≠ i2 → i1 ≠ i2 →
      4 ≤ (colset S i0).card → 3 ≤ (colset S i1).card →
      (∀ p : Cell 5, p.1 ∉ A → p.1 = i0 ∨ p.1 = i1) → Emb MK51 S ∨ Emb PKs S := by
    intro i0 i1 h01 hi0 hi1 h02 h12 h4 h3 hrows
    obtain ⟨cs, hcs⟩ := exists_almost_full S i0 (by omega)
    by_cases hgood : (i0, cs) ∈ S ∨ cs = c0
    · obtain ⟨c1, hc1, hne⟩ := exists_col S i1 {c0} (by rw [Finset.card_singleton]; omega)
      have hne' : c1 ≠ c0 := fun h => hne (by rw [h]; exact Finset.mem_singleton_self _)
      left
      refine mk51_of S i0 i1 i2 c1 c0 h01 h02 h12 hne' hc1 hi2 (fun c _ hc => ?_)
      by_cases h : c = cs
      · rcases hgood with hg | hg
        · rw [h]; exact hg
        · exact absurd (h.trans hg) hc
      · exact hcs c h
    · push Not at hgood
      obtain ⟨hmiss0, hcs0⟩ := hgood
      by_cases h1s : (i1, cs) ∈ S
      · left
        exact mk51_of S i0 i1 i2 cs c0 h01 h02 h12 hcs0 h1s hi2 (fun c h _ => hcs c h)
      · right
        -- the two missing cells are `(i0, cs)` and `(i1, cs)`
        have hpairsub : ({(i0, cs), (i1, cs)} : Finset (Cell 5)) ⊆ T \ S := by
          intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hp
          · exact Finset.mem_sdiff.mpr ⟨hTmem _ _ hi0, hmiss0⟩
          · rw [Finset.mem_singleton] at hp
            rw [hp]
            exact Finset.mem_sdiff.mpr ⟨hTmem _ _ hi1, h1s⟩
        have hpc : ({(i0, cs), (i1, cs)} : Finset (Cell 5)).card = 2 :=
          Finset.card_pair (fun h => h01 (congrArg Prod.fst h))
        have heq : ({(i0, cs), (i1, cs)} : Finset (Cell 5)) = T \ S :=
          Finset.eq_of_subset_of_card_le hpairsub (by rw [hpc]; exact hmiss)
        have hin : ∀ q ∈ T, q ≠ (i0, cs) → q ≠ (i1, cs) → q ∈ S := by
          intro q hq h1 h2
          by_contra hnot
          have : q ∈ T \ S := Finset.mem_sdiff.mpr ⟨hq, hnot⟩
          rw [← heq] at this
          rcases Finset.mem_insert.mp this with h | h
          · exact h1 h
          · exact h2 (Finset.mem_singleton.mp h)
        obtain ⟨ρ, hρ⟩ := Equiv.Perm.exists_extending_pair (![0, 1] : Fin 2 → Fin 5) ![i0, i1]
          (by decide) (inj2 h01)
        have hcc : (c0 : Fin 5) ≠ cs := Ne.symm hcs0
        obtain ⟨γ, hγ⟩ := Equiv.Perm.exists_extending_pair (![0, 4] : Fin 2 → Fin 5) ![c0, cs]
          (by decide) (inj2 hcc)
        have r0' : ρ 0 = i0 := hρ 0
        have r1' : ρ 1 = i1 := hρ 1
        have g0 : γ 0 = c0 := hγ 0
        have g4 : γ 4 = cs := hγ 1
        refine ⟨ρ, γ, ?_⟩
        rintro ⟨i, j⟩ hp
        rcases hp with ⟨hi, hj⟩ | hj
        · simp only at hi hj
          have hjc : γ j ≠ cs := fun h => by
            have : j = 4 := γ.injective (h.trans g4.symm)
            rw [this] at hj
            exact absurd hj (by decide)
          have hρi : ρ i = i0 ∨ ρ i = i1 := by
            have : i = 0 ∨ i = 1 := by
              have hall : ∀ i : Fin 5, i.val < 2 → i = 0 ∨ i = 1 := by decide
              exact hall i hi
            rcases this with rfl | rfl
            · exact Or.inl r0'
            · exact Or.inr r1'
          have hnotA : ρ i ∉ A := by
            rcases hρi with h | h <;> rw [h] <;> assumption
          exact hin _ (hTmem _ _ hnotA) (fun h => hjc (congrArg Prod.snd h))
            (fun h => hjc (congrArg Prod.snd h))
        · simp only at hj
          show (ρ i, γ j) ∈ S
          rw [hj, g0]
          have hne : ∀ r : Fin 5, (ρ i, c0) ≠ (r, cs) := fun r h => hcc (congrArg Prod.snd h)
          refine hin _ ?_ (hne _) (hne _)
          by_cases hA' : ρ i ∈ A
          · exact Finset.mem_union_left _ (Finset.mem_product.mpr
              ⟨hA', by rw [hc0]; exact Finset.mem_singleton_self _⟩)
          · exact hTmem _ _ hA'
  have hrows : ∀ p : Cell 5, p.1 ∉ A → p.1 = r0 ∨ p.1 = r1 := by
    intro p hp
    have : p.1 ∈ Aᶜ := Finset.mem_compl.mpr hp
    rw [hrr] at this
    simpa using this
  have := hle r0
  have := hle r1
  by_cases hbig : 4 ≤ (colset S r0).card
  · exact core r0 r1 hr01 hr0 hr1 hi2r0 hi2r1 hbig (by omega) hrows
  · exact core r1 r0 hr01.symm hr1 hr0 hi2r1 hi2r0 (by omega) (by omega)
      (fun p hp => (hrows p hp).symm)

/-- At least 11 cells: a 4-matching or one of six patterns. -/
theorem emb11 (S : Finset (Cell 5)) (h : 11 ≤ S.card) :
    Emb (Pdiag 4) S ∨ (Emb MK51 S ∨ Emb Pz6 S) ∨ (Emb (PT MK51) S ∨ Emb (PT Pz6) S)
      ∨ (Emb MK51 S ∨ Emb PKs S) ∨ (Emb (PT MK51) S ∨ Emb (PT PKs) S) := by
  classical
  rcases emb_diag_or_cover S 4 (by norm_num) with h4 | ⟨A, N, hcov, hAN⟩
  · exact Or.inl h4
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
      apply rowcase11 S Aᶜ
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
      have := rowcase11 (S.image Prod.swap) N hn (by
        intro p hp
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        exact hcov q hq (by rw [hAu]; exact Finset.mem_univ _)) (by rw [card_image_swap]; exact h)
      exact this.imp emb_transpose emb_transpose
    · right; right; left
      exact Kcase11 S A N ha hn hcov h
    · right; right; right
      have := Kcase11 (S.image Prod.swap) Nᶜ Aᶜ (by rw [Finset.card_compl, hn]; rfl)
        (by rw [Finset.card_compl, ha]; rfl) (by
          intro p hp hpN
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
          simp only [Prod.fst_swap, Prod.snd_swap, Finset.mem_compl] at hpN ⊢
          intro hqA
          exact hpN (hcov q hq hqA)) (by rw [card_image_swap]; exact h)
      exact this.imp emb_transpose emb_transpose

/-- Two rows containing 10 cells of `S`. -/
theorem tworows (S : Finset (Cell 5)) (R : Finset (Fin 5)) (hR : R.card = 2)
    (hsub : ∀ p ∈ S, p.1 ∈ R) (h10 : 10 ≤ S.card) : Emb PF34 S := by
  classical
  have hSF : S ⊆ R ×ˢ (Finset.univ : Finset (Fin 5)) := fun p hp =>
    Finset.mem_product.mpr ⟨hsub p hp, Finset.mem_univ _⟩
  have hcard : (R ×ˢ (Finset.univ : Finset (Fin 5))).card ≤ S.card := by
    rw [Finset.card_product, hR, Finset.card_univ, Fintype.card_fin]; exact h10
  have hS : S = R ×ˢ (Finset.univ : Finset (Fin 5)) := Finset.eq_of_subset_of_card_le hSF hcard
  obtain ⟨r0, r1, hr01, hrr⟩ := Finset.card_eq_two.mp hR
  obtain ⟨ρ, hρ⟩ := Equiv.Perm.exists_extending_pair (![0, 1] : Fin 2 → Fin 5) ![r0, r1]
    (by decide) (inj2 hr01)
  have e0 : ρ 0 = r0 := hρ 0
  have e1 : ρ 1 = r1 := hρ 1
  refine ⟨ρ, 1, ?_⟩
  intro p hp
  rw [hS, Finset.mem_product]
  refine ⟨?_, Finset.mem_univ _⟩
  rcases PF34_row p hp with h | h
  · rw [h, e0, hrr]; simp
  · rw [h, e1, hrr]; simp

/-- At least 10 cells without a 3-matching: two rows or two columns. -/
theorem emb10 (S : Finset (Cell 5)) (h : 10 ≤ S.card) (hno : ¬Emb (Pdiag 3) S) :
    Emb PF34 S ∨ Emb (PT PF34) S := by
  classical
  rcases emb_diag_or_cover S 3 (by norm_num) with h3 | ⟨A, N, hcov, hAN⟩
  · exact absurd h3 hno
  · have hc := card_le_of_cover S A N hcov
    have hA : A.card ≤ 5 := by simpa using Finset.card_le_univ A
    have hN : N.card ≤ 5 := by simpa using Finset.card_le_univ N
    have hcases : (A.card = 3 ∧ N.card = 0) ∨ (A.card = 5 ∧ N.card = 2) := by
      generalize A.card = a at *
      generalize N.card = n at *
      interval_cases a <;> interval_cases n <;> omega
    rcases hcases with ⟨ha, hn⟩ | ⟨ha, hn⟩
    · left
      have hN0 : N = ∅ := Finset.card_eq_zero.mp hn
      apply tworows S Aᶜ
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
      apply tworows _ N hn
      · intro p hp
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        exact hcov q hq (by rw [hAu]; exact Finset.mem_univ _)
      · rw [card_image_swap]; exact h

end Perm5
