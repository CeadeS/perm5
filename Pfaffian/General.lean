/-
The Pfaffian of every order `2 n ≥ 14`: `dc(pf_{2n}) ≥ 6 n - 5` and `sdc(pf_{2n}) ≥ 12 n - 11`.

The Erdős–Gallai bound for graphs on `2 n` vertices without a matching of size `n - 1` is
`C(2 n - 3, 2)` for `n ≥ 7` (`eg_gen`), and `C(2 n, 2) - C(2 n - 3, 2) = 6 n - 6`.
-/
import Pfaffian.Main

open Finset Matrix

noncomputable section

namespace Pfaffian

open Hafnian

/-- `2 * C(x, 2) = x * (x - 1)`. -/
theorem two_mul_choose_two (x : ℕ) : 2 * x.choose 2 = x * (x - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self x).two_dvd

/-- The number of edges of the complete graph on `m` vertices. -/
theorem card_edge_eq (m : ℕ) : Fintype.card (Edge m) = m.choose 2 := by
  classical
  let f : Edge m → (univ : Finset (Fin m)).powersetCard 2 := fun e =>
    ⟨ends e, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_ends e⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro e e' h
      exact ends_injective (congrArg Subtype.val h)
    · rintro ⟨T, hT⟩
      obtain ⟨e₀, he₀⟩ := exists_edge_of_card_two T (Finset.mem_powersetCard.mp hT).2
      exact ⟨e₀, Subtype.ext he₀⟩
  rw [Fintype.card_of_bijective hf, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- The edges with both ends below `L`. -/
theorem card_below_le {m : ℕ} (L : ℕ) (hL : L ≤ m) :
    (univ.filter fun e : Edge m => e.1.2.val < L).card ≤ L.choose 2 := by
  classical
  have hcard : (univ.filter fun v : Fin m => v.val < L).card = L := by
    have : (univ.filter fun v : Fin m => v.val < L)
        = (univ : Finset (Fin L)).map (Fin.castLEEmb hL) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply]
      constructor
      · intro hv
        exact ⟨⟨v.val, hv⟩, rfl⟩
      · rintro ⟨w, rfl⟩
        exact w.isLt
    rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  calc (univ.filter fun e : Edge m => e.1.2.val < L).card
      ≤ ((univ.filter fun v : Fin m => v.val < L).powersetCard 2).card := by
        refine Finset.card_le_card_of_injOn ends ?_ (fun e _ e' _ h => ends_injective h)
        intro e he
        have he2 : e.1.2.val < L := (Finset.mem_filter.mp he).2
        have he1 : e.1.1.val < L := lt_trans (Fin.lt_def.mp e.2) he2
        rw [Finset.mem_coe, Finset.mem_powersetCard]
        refine ⟨fun v hv => ?_, card_ends e⟩
        rcases mem_ends.mp hv with rfl | rfl <;> simp [he1, he2]
    _ = L.choose 2 := by rw [Finset.card_powersetCard, hcard]

/-- The edges from below `a` to at least `L`. -/
theorem card_cross_le {m : ℕ} (a L : ℕ) :
    (univ.filter fun e : Edge m => e.1.1.val < a ∧ L ≤ e.1.2.val).card ≤ a * (m - L) := by
  classical
  have h1 : (univ.filter fun v : Fin m => v.val < a).card ≤ a := by
    calc (univ.filter fun v : Fin m => v.val < a).card
        ≤ (Finset.range a).card := Finset.card_le_card_of_injOn (fun v => v.val)
          (fun v hv => by simpa using (Finset.mem_filter.mp hv).2)
          (fun v _ w _ h => Fin.ext h)
      _ = a := Finset.card_range a
  have h2 : (univ.filter fun v : Fin m => L ≤ v.val).card ≤ m - L := by
    calc (univ.filter fun v : Fin m => L ≤ v.val).card
        ≤ (Finset.Ico L m).card := Finset.card_le_card_of_injOn (fun v => v.val)
          (fun v hv => by
            have := (Finset.mem_filter.mp hv).2
            simp only [Finset.mem_coe, Finset.mem_Ico]
            exact ⟨this, v.isLt⟩)
          (fun v _ w _ h => Fin.ext h)
      _ = m - L := Nat.card_Ico L m
  calc (univ.filter fun e : Edge m => e.1.1.val < a ∧ L ≤ e.1.2.val).card
      ≤ ((univ.filter fun v : Fin m => v.val < a) ×ˢ
          (univ.filter fun v : Fin m => L ≤ v.val)).card := by
        refine Finset.card_le_card_of_injOn (fun e => e.1) ?_ (fun e _ e' _ h => Subtype.ext h)
        intro e he
        obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp he
        simp [h1, h2]
    _ ≤ a * (m - L) := by
        rw [Finset.card_product]
        exact Nat.mul_le_mul h1 h2

/-- **Erdős–Gallai for `n ≥ 7`.** A graph on `2 n` vertices without a matching of size
`n - 1` has at most `C(2 n - 3, 2)` edges. -/
theorem eg_gen {n : ℕ} (hn : 7 ≤ n) (T : Finset (Edge (2 * n)))
    (h : ¬ HasMatching T (n - 1)) : T.card ≤ (2 * n - 3).choose 2 := by
  classical
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 2 := ⟨n - 2, by omega⟩
  have h' : ¬ HasMatching T (t + 1) := by
    have e : t + 2 - 1 = t + 1 := by omega
    rwa [e] at h
  refine eg_bound T t (by omega) h' _ fun a => ?_
  have ha := a.isLt
  set L := 2 * t + 1 - a.val with hL
  have hsub : (univ.filter fun e : Edge (2 * (t + 2)) =>
      e.1.1.val < a.val ∨ e.1.2.val < 2 * t + 1 - a.val)
      ⊆ (univ.filter fun e : Edge (2 * (t + 2)) => e.1.2.val < L) ∪
        (univ.filter fun e : Edge (2 * (t + 2)) => e.1.1.val < a.val ∧ L ≤ e.1.2.val) := by
    intro e he
    rw [Finset.mem_filter] at he
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h2 : e.1.2.val < L
    · exact Or.inl ⟨Finset.mem_univ _, h2⟩
    · refine Or.inr ⟨Finset.mem_univ _, ?_, by omega⟩
      rcases he.2 with h1 | h1
      · exact h1
      · exact absurd h1 (by omega)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  refine (Nat.add_le_add (card_below_le L (by omega)) (card_cross_le a.val L)).trans ?_
  -- arithmetic: `C(L, 2) + a (2 n - L) ≤ C(2 n - 3, 2)`
  have hLa : L + a.val = 2 * (t + 2) - 3 := by omega
  have e1 := two_mul_choose_two L
  have e2 := two_mul_choose_two (2 * (t + 2) - 3)
  rw [← hLa] at e2 ⊢
  have hm : 2 * (t + 2) - L = 3 + a.val := by omega
  rw [hm]
  have hL1 : 1 ≤ L := by omega
  have hbig : a.val * (7 + a.val) ≤ 2 * L * a.val := by
    have : 7 + a.val ≤ 2 * L := by omega
    nlinarith
  clear_value L
  clear hsub hL hm hLa
  generalize a.val = b at *
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  rw [Nat.add_sub_cancel] at e1
  rw [show L' + 1 + b - 1 = L' + b by omega] at e2
  nlinarith

variable {F : Type*} [Field F] [Infinite F] {n k : ℕ}

theorem card_diff (hn : 2 ≤ n) :
    Fintype.card (Edge (2 * n)) = (2 * n - 3).choose 2 + (6 * n - 6) := by
  rw [card_edge_eq]
  have e1 := two_mul_choose_two (2 * n)
  have e2 := two_mul_choose_two (2 * n - 3)
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 2 := ⟨n - 2, by omega⟩
  rw [show 2 * (s + 2) - 3 = 2 * s + 1 by omega] at e2 ⊢
  rw [show 2 * (s + 2) - 1 = 2 * s + 3 by omega] at e1
  rw [show 2 * s + 1 - 1 = 2 * s by omega] at e2
  rw [show 6 * (s + 2) - 6 = 6 * s + 6 by omega]
  nlinarith

/-- **`dc(pf_{2n}) ≥ 6 n - 5`** for `n ≥ 7`, over every infinite field. -/
theorem dc_pf_gen (hn : 7 ≤ n) {A₀ : Matrix (Fin k) (Fin k) F}
    {A₁ : (Edge (2 * n) → F) →ₗ[F] Matrix (Fin k) (Fin k) F}
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) : 6 * n - 5 ≤ k := by
  have := dc_pf_ge (by omega) _ (eg_gen hn) A₀ A₁ hdet
  rw [card_diff (by omega)] at this
  omega

/-- **`sdc(pf_{2n}) ≥ 12 n - 11`** for `n ≥ 7`, over every infinite field with `2 ≠ 0`. -/
theorem sdc_pf_gen (h2 : (2 : F) ≠ 0) (hn : 7 ≤ n) {A₀ : Matrix (Fin k) (Fin k) F}
    {A₁ : (Edge (2 * n) → F) →ₗ[F] Matrix (Fin k) (Fin k) F}
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ x, (A₁ x)ᵀ = A₁ x)
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) : 12 * n - 11 ≤ k := by
  have := sdc_pf_ge h2 (by omega) _ (eg_gen hn) A₀ A₁ hsym₀ hsym₁ hdet
  rw [card_diff (by omega)] at this
  omega

end Pfaffian
