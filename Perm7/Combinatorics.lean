/-
Combinatorics on the 7×7 grid: sets of cells without a matching of size 6 or 5.
-/
import PermN.Matching

open Finset PermN

namespace Perm7

/-- Pattern: the cells `(0,0), (1,1), (2,2)` and `(3,3), …, (3,6)`. -/
def PF34 (p : Cell 7) : Prop := p = (0, 0) ∨ p = (1, 1) ∨ p = (2, 2) ∨ (p.1 = 3 ∧ 3 ≤ p.2.val)
/-- Pattern of rank 6: a matching of size 5 and two more cells in the first row. -/
def MK71 (p : Cell 7) : Prop :=
  p = (0, 0) ∨ p = (1, 1) ∨ p = (2, 2) ∨ p = (3, 3) ∨ p = (4, 4) ∨ p = (0, 5) ∨ p = (0, 6)

instance : DecidablePred PF34 := fun p => by unfold PF34; infer_instance
instance : DecidablePred MK71 := fun p => by unfold MK71; infer_instance

theorem PF34_row : ∀ p : Cell 7, PF34 p → p.1.val < 4 := by decide

theorem inj5 {i0 i1 i2 i3 i4 : Fin 7} (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h03 : i0 ≠ i3)
    (h04 : i0 ≠ i4) (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h14 : i1 ≠ i4) (h23 : i2 ≠ i3)
    (h24 : i2 ≠ i4) (h34 : i3 ≠ i4) :
    Function.Injective (![i0, i1, i2, i3, i4] : Fin 5 → Fin 7) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

theorem inj4 {i0 i1 i2 i3 : Fin 7} (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h03 : i0 ≠ i3)
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3) :
    Function.Injective (![i0, i1, i2, i3] : Fin 4 → Fin 7) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

/-- Building an embedding of `MK71`. -/
theorem mk71_of (S : Finset (Cell 7)) (i0 i1 i2 i3 i4 c1 c2 c3 c4 : Fin 7)
    (hrows : Function.Injective (![i0, i1, i2, i3, i4] : Fin 5 → Fin 7))
    (hcols : Function.Injective (![c1, c2, c3, c4] : Fin 4 → Fin 7))
    (h1 : (i1, c1) ∈ S) (h2 : (i2, c2) ∈ S) (h3 : (i3, c3) ∈ S) (h4 : (i4, c4) ∈ S)
    (h0 : ∀ c, (i0, c) ∈ S) : Emb MK71 S := by
  obtain ⟨ρ, hρ⟩ := Equiv.Perm.exists_extending_pair (![0, 1, 2, 3, 4] : Fin 5 → Fin 7)
    ![i0, i1, i2, i3, i4] (by decide) hrows
  obtain ⟨γ, hγ⟩ := Equiv.Perm.exists_extending_pair (![1, 2, 3, 4] : Fin 4 → Fin 7)
    ![c1, c2, c3, c4] (by decide) hcols
  have r0 : ρ 0 = i0 := hρ 0
  have r1 : ρ 1 = i1 := hρ 1
  have r2 : ρ 2 = i2 := hρ 2
  have r3 : ρ 3 = i3 := hρ 3
  have r4 : ρ 4 = i4 := hρ 4
  have g1 : γ 1 = c1 := hγ 0
  have g2 : γ 2 = c2 := hγ 1
  have g3 : γ 3 = c3 := hγ 2
  have g4 : γ 4 = c4 := hγ 3
  refine ⟨ρ, γ, ?_⟩
  rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · show (ρ 0, γ 0) ∈ S
    rw [r0]; exact h0 _
  · show (ρ 1, γ 1) ∈ S
    rw [r1, g1]; exact h1
  · show (ρ 2, γ 2) ∈ S
    rw [r2, g2]; exact h2
  · show (ρ 3, γ 3) ∈ S
    rw [r3, g3]; exact h3
  · show (ρ 4, γ 4) ∈ S
    rw [r4, g4]; exact h4
  · show (ρ 0, γ 5) ∈ S
    rw [r0]; exact h0 _
  · show (ρ 0, γ 6) ∈ S
    rw [r0]; exact h0 _

/-- Five rows containing at least 33 cells of `S`. -/
theorem rowcase33 (S : Finset (Cell 7)) (R : Finset (Fin 7)) (hR : R.card = 5)
    (hsub : ∀ p ∈ S, p.1 ∈ R) (h33 : 33 ≤ S.card) : Emb MK71 S := by
  classical
  have hsum := card_eq_sum_colset S R hsub
  have hle : ∀ r, (colset S r).card ≤ 7 := fun r => card_colset_le S r
  have hbig : ∀ r ∈ R, 5 ≤ (colset S r).card := by
    intro r hr
    have h1 : ∑ x ∈ R.erase r, (colset S x).card ≤ ∑ _x ∈ R.erase r, 7 :=
      Finset.sum_le_sum fun x _ => hle x
    simp only [Finset.sum_const, Finset.card_erase_of_mem hr, hR, smul_eq_mul] at h1
    have h2 := Finset.add_sum_erase R (fun x => (colset S x).card) hr
    omega
  obtain ⟨i0, hi0, h7⟩ : ∃ i0 ∈ R, 7 ≤ (colset S i0).card := by
    by_contra hno
    push Not at hno
    have : ∑ r ∈ R, (colset S r).card ≤ ∑ _r ∈ R, 6 :=
      Finset.sum_le_sum fun r hr => by have := hno r hr; omega
    simp only [Finset.sum_const, hR, smul_eq_mul] at this
    omega
  have hall : ∀ c, (i0, c) ∈ S := full_of_card S i0 (le_antisymm (hle i0) h7)
  have hE : (R.erase i0).card = 4 := by rw [Finset.card_erase_of_mem hi0, hR]
  let f := (R.erase i0).orderEmbOfFin hE
  have hf : ∀ k, f k ∈ R ∧ i0 ≠ f k := fun k => by
    have := Finset.orderEmbOfFin_mem (R.erase i0) hE k
    exact ⟨Finset.mem_of_mem_erase this, (Finset.ne_of_mem_erase this).symm⟩
  have hfi : ∀ a b : Fin 4, a ≠ b → f a ≠ f b := fun a b h h' => h (f.injective h')
  have b1 := hbig _ (hf 0).1
  have b2 := hbig _ (hf 1).1
  have b3 := hbig _ (hf 2).1
  have b4 := hbig _ (hf 3).1
  obtain ⟨c1, hc1, -⟩ := exists_col S (f 0) ∅ (by rw [Finset.card_empty]; omega)
  obtain ⟨c2, hc2, hne2⟩ := exists_col S (f 1) {c1} (by rw [Finset.card_singleton]; omega)
  obtain ⟨c3, hc3, hne3⟩ := exists_col S (f 2) {c1, c2}
    (by have := Finset.card_le_two (a := c1) (b := c2); omega)
  obtain ⟨c4, hc4, hne4⟩ := exists_col S (f 3) {c1, c2, c3}
    (by have := Finset.card_le_three (a := c1) (b := c2) (c := c3); omega)
  have e12 : c1 ≠ c2 := fun h => hne2 (by rw [h]; exact Finset.mem_singleton_self _)
  have e13 : c1 ≠ c3 := fun h => hne3 (by rw [h]; simp)
  have e23 : c2 ≠ c3 := fun h => hne3 (by rw [h]; simp)
  have e14 : c1 ≠ c4 := fun h => hne4 (by rw [h]; simp)
  have e24 : c2 ≠ c4 := fun h => hne4 (by rw [h]; simp)
  have e34 : c3 ≠ c4 := fun h => hne4 (by rw [h]; simp)
  exact mk71_of S i0 (f 0) (f 1) (f 2) (f 3) c1 c2 c3 c4
    (inj5 (hf 0).2 (hf 1).2 (hf 2).2 (hf 3).2 (hfi 0 1 (by decide)) (hfi 0 2 (by decide))
      (hfi 0 3 (by decide)) (hfi 1 2 (by decide)) (hfi 1 3 (by decide)) (hfi 2 3 (by decide)))
    (inj4 e12 e13 e14 e23 e24 e34) hc1 hc2 hc3 hc4 hall

/-- At least 33 cells: a 6-matching or the pattern `MK71` (or its transpose). -/
theorem emb33 (S : Finset (Cell 7)) (h : 33 ≤ S.card) :
    Emb (Pdiag 6) S ∨ Emb MK71 S ∨ Emb (PT MK71) S := by
  classical
  rcases emb_diag_or_cover S 6 (by norm_num) with h6 | ⟨A, N, hcov, hAN⟩
  · exact Or.inl h6
  · right
    have hc := card_le_of_cover S A N hcov
    have hA : A.card ≤ 7 := by simpa using Finset.card_le_univ A
    have hN : N.card ≤ 7 := by simpa using Finset.card_le_univ N
    have hcases : (A.card = 2 ∧ N.card = 0) ∨ (A.card = 7 ∧ N.card = 5) := by
      generalize A.card = a at *
      generalize N.card = n at *
      interval_cases a <;> interval_cases n <;> omega
    rcases hcases with ⟨ha, hn⟩ | ⟨ha, hn⟩
    · left
      have hN0 : N = ∅ := Finset.card_eq_zero.mp hn
      apply rowcase33 S Aᶜ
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
      apply rowcase33 _ N hn
      · intro p hp
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        exact hcov q hq (by rw [hAu]; exact Finset.mem_univ _)
      · rw [card_image_swap]; exact h

/-- Four rows containing 28 cells of `S`. -/
theorem fourrows (S : Finset (Cell 7)) (R : Finset (Fin 7)) (hR : R.card = 4)
    (hsub : ∀ p ∈ S, p.1 ∈ R) (h28 : 28 ≤ S.card) : Emb PF34 S := by
  classical
  have hSF : S ⊆ R ×ˢ (Finset.univ : Finset (Fin 7)) := fun p hp =>
    Finset.mem_product.mpr ⟨hsub p hp, Finset.mem_univ _⟩
  have hcard : (R ×ˢ (Finset.univ : Finset (Fin 7))).card ≤ S.card := by
    rw [Finset.card_product, hR, Finset.card_univ, Fintype.card_fin]; exact h28
  have hS : S = R ×ˢ (Finset.univ : Finset (Fin 7)) := Finset.eq_of_subset_of_card_le hSF hcard
  obtain ⟨ρ, hρR, -, -⟩ := rows_two R 0 0 0 1 (by rw [hR]; decide) (by rw [hR]; decide)
    (by decide)
  refine ⟨ρ, 1, ?_⟩
  intro p hp
  rw [hS, Finset.mem_product]
  exact ⟨hρR _ (by rw [hR]; exact PF34_row p hp), Finset.mem_univ _⟩

/-- At least 28 cells without a 5-matching: four rows or four columns. -/
theorem emb28 (S : Finset (Cell 7)) (h : 28 ≤ S.card) (hno : ¬Emb (Pdiag 5) S) :
    S.card ≤ 28 ∧ (Emb PF34 S ∨ Emb (PT PF34) S) := by
  classical
  rcases emb_diag_or_cover S 5 (by norm_num) with h5 | ⟨A, N, hcov, hAN⟩
  · exact absurd h5 hno
  · have hc := card_le_of_cover S A N hcov
    have hA : A.card ≤ 7 := by simpa using Finset.card_le_univ A
    have hN : N.card ≤ 7 := by simpa using Finset.card_le_univ N
    have hcases : (A.card = 3 ∧ N.card = 0) ∨ (A.card = 7 ∧ N.card = 4) := by
      generalize A.card = a at *
      generalize N.card = n at *
      interval_cases a <;> interval_cases n <;> omega
    have hle : S.card ≤ 28 := by
      rcases hcases with ⟨ha, hn⟩ | ⟨ha, hn⟩ <;> rw [ha, hn] at hc <;> omega
    refine ⟨hle, ?_⟩
    rcases hcases with ⟨ha, hn⟩ | ⟨ha, hn⟩
    · left
      have hN0 : N = ∅ := Finset.card_eq_zero.mp hn
      apply fourrows S Aᶜ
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
      apply fourrows _ N hn
      · intro p hp
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        exact hcov q hq (by rw [hAu]; exact Finset.mem_univ _)
      · rw [card_image_swap]; exact h

end Perm7
