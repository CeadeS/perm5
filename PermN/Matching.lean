/-
Generic combinatorics on the `n × n` grid: Hall's theorem with deficiency (a König-type
statement), embeddings of patterns, and the transport of witnesses from standard position.
-/
import PermN.Torus

open Matrix Finset

namespace PermN

variable {n : ℕ}

/-- The pattern `P` embeds into `S` after permuting rows and columns. -/
def Emb (P : Cell n → Prop) (S : Finset (Cell n)) : Prop :=
  ∃ ρ γ : Equiv.Perm (Fin n), ∀ p, P p → (ρ p.1, γ p.2) ∈ S

theorem Emb.mono {P Q : Cell n → Prop} {S : Finset (Cell n)} (h : ∀ p, Q p → P p) :
    Emb P S → Emb Q S := fun ⟨ρ, γ, hP⟩ => ⟨ρ, γ, fun p hp => hP p (h p hp)⟩

/-- Pattern: the diagonal matching of size `t` in standard position. -/
def Pdiag (t : ℕ) (p : Cell n) : Prop := p.1.val = p.2.val ∧ p.1.val < t

instance (t : ℕ) : DecidablePred (Pdiag (n := n) t) := fun p => by unfold Pdiag; infer_instance

/-- Hall's theorem with deficiency: a matching of size `t` or a small cover. -/
theorem matching_or_cover (S : Finset (Cell n)) (t : ℕ) (ht : t ≤ n) :
    (∃ f : Fin t → Cell n, (∀ k, f k ∈ S) ∧ Function.Injective (fun k => (f k).1) ∧
        Function.Injective (fun k => (f k).2)) ∨
    (∃ A N : Finset (Fin n), (∀ p ∈ S, p.1 ∈ A → p.2 ∈ N) ∧ N.card + n + 1 ≤ A.card + t) := by
  classical
  let nb : Fin n → Finset (Fin n ⊕ Fin (n - t)) := fun i =>
    (S.filter (fun p => p.1 = i)).image (fun p => Sum.inl p.2) ∪ Finset.univ.image Sum.inr
  by_cases hH : ∀ s : Finset (Fin n), s.card ≤ (s.biUnion nb).card
  · left
    obtain ⟨f, hfinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective nb).mp hH
    let A' : Finset (Fin n) := Finset.univ.filter (fun i => (f i).isLeft)
    have hcompl : (A'ᶜ).card ≤ n - t := by
      have h1 : (A'ᶜ).card ≤ (Finset.univ.image (Sum.inr : Fin (n - t) → Fin n ⊕ Fin (n - t))).card := by
        apply Finset.card_le_card_of_injOn (fun i => f i)
        · intro i hi
          have hi' : ¬(f i).isLeft := by simpa [A'] using hi
          cases hfi : f i with
          | inl j => simp [hfi] at hi'
          | inr j => exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hfi.symm⟩
        · intro i _ j _ h
          exact hfinj h
      have h2 : (Finset.univ.image (Sum.inr : Fin (n - t) → Fin n ⊕ Fin (n - t))).card ≤ n - t := by
        have := Finset.card_image_le (s := (Finset.univ : Finset (Fin (n - t))))
          (f := (Sum.inr : Fin (n - t) → Fin n ⊕ Fin (n - t)))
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
      have hsub : N.image (Sum.inl : Fin n → Fin n ⊕ Fin (n - t))
          ∪ Finset.univ.image (Sum.inr : Fin (n - t) → Fin n ⊕ Fin (n - t)) ⊆ s.biUnion nb := by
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
      have hdisj : Disjoint (N.image (Sum.inl : Fin n → Fin n ⊕ Fin (n - t)))
          (Finset.univ.image (Sum.inr : Fin (n - t) → Fin n ⊕ Fin (n - t))) := by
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
theorem card_le_of_cover (S : Finset (Cell n)) (A N : Finset (Fin n))
    (h : ∀ p ∈ S, p.1 ∈ A → p.2 ∈ N) : S.card ≤ A.card * N.card + (n - A.card) * n := by
  classical
  have hsub : S ⊆ A ×ˢ N ∪ Aᶜ ×ˢ (Finset.univ : Finset (Fin n)) := by
    intro p hp
    by_cases hpA : p.1 ∈ A
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hpA, h p hp hpA⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_product.mpr ⟨Finset.mem_compl.mpr hpA, Finset.mem_univ _⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (A ×ˢ N) (Aᶜ ×ˢ (Finset.univ : Finset (Fin n)))
  rw [Finset.card_product, Finset.card_product, Finset.card_compl, Finset.card_univ,
    Fintype.card_fin] at h2
  omega

/-- An injective map from an initial segment extends to a permutation. -/
theorem perm_of_inj_fin {r : ℕ} (hr : r ≤ n) (g : Fin r → Fin n) (hg : Function.Injective g) :
    ∃ ρ : Equiv.Perm (Fin n), ∀ k : Fin r, ρ (Fin.castLE hr k) = g k :=
  Equiv.Perm.exists_extending_pair (fun k : Fin r => Fin.castLE hr k) g
    (Fin.castLE_injective hr) hg

/-- More than `(t - 1) n` cells contain a matching of size `t`. -/
theorem emb_diag (S : Finset (Cell n)) (t : ℕ) (ht : t ≤ n) (h : (t - 1) * n < S.card) :
    Emb (Pdiag t) S := by
  rcases matching_or_cover S t ht with ⟨f, hfS, hrow, hcol⟩ | ⟨A, N, hcov, hAN⟩
  · obtain ⟨ρ, hρ⟩ := perm_of_inj_fin ht (fun k => (f k).1) hrow
    obtain ⟨γ, hγ⟩ := perm_of_inj_fin ht (fun k => (f k).2) hcol
    refine ⟨ρ, γ, ?_⟩
    rintro ⟨i, j⟩ ⟨hij, hi⟩
    simp only at hij hi
    have e1 : i = Fin.castLE ht ⟨i.val, hi⟩ := Fin.ext rfl
    have e2 : j = Fin.castLE ht ⟨i.val, hi⟩ := Fin.ext hij.symm
    have : (ρ i, γ j) = f ⟨i.val, hi⟩ := by
      conv_lhs => rw [e1, e2, hρ, hγ]
    rw [this]
    exact hfS _
  · exfalso
    have hc := card_le_of_cover S A N hcov
    have hA : A.card ≤ n := by simpa using Finset.card_le_univ A
    have h1 : A.card * N.card ≤ n * N.card := Nat.mul_le_mul_right _ hA
    have h2 : N.card + (n - A.card) ≤ t - 1 := by omega
    have h3 : n * (N.card + (n - A.card)) ≤ n * (t - 1) := Nat.mul_le_mul_left _ h2
    rw [Nat.mul_add] at h3
    have h4 : (n - A.card) * n = n * (n - A.card) := Nat.mul_comm _ _
    have h5 : (t - 1) * n = n * (t - 1) := Nat.mul_comm _ _
    omega

/-- The transposed pattern. -/
def PT (P : Cell n → Prop) : Cell n → Prop := fun p => P (p.2, p.1)

instance (P : Cell n → Prop) [DecidablePred P] : DecidablePred (PT P) :=
  fun p => by unfold PT; infer_instance

theorem emb_transpose {P : Cell n → Prop} {S : Finset (Cell n)}
    (h : Emb P (S.image Prod.swap)) : Emb (PT P) S := by
  obtain ⟨ρ, γ, h⟩ := h
  refine ⟨γ, ρ, ?_⟩
  intro p hp
  have := h (p.2, p.1) hp
  obtain ⟨q, hq, hqe⟩ := Finset.mem_image.mp this
  have : q = (γ p.1, ρ p.2) := by
    have := congrArg Prod.swap hqe
    simpa using this
  rw [← this]; exact hq

theorem card_image_swap (S : Finset (Cell n)) : (S.image Prod.swap).card = S.card :=
  Finset.card_image_of_injective _ Prod.swap_injective

/-- A row permutation mapping the first `|R|` rows onto `R`, with up to two prescribed rows
in the first two positions. -/
theorem rows_two (R : Finset (Fin n)) (x1 y1 : Fin n) (i0 i1 : Fin n)
    (h0 : i0.val < R.card) (h1 : i1.val < R.card) (h01 : i0 ≠ i1) :
    ∃ ρ : Equiv.Perm (Fin n), (∀ i : Fin n, i.val < R.card → ρ i ∈ R) ∧
      (x1 ∈ R → ρ i0 = x1) ∧ (y1 ∈ R → ρ i0 = y1 ∨ ρ i1 = y1) := by
  classical
  have hRn : R.card ≤ n := by simpa using Finset.card_le_univ R
  let GoodP : Equiv.Perm (Fin n) → Prop := fun ρ =>
    (∀ i : Fin n, i.val < R.card → ρ i ∈ R) ∧ (∀ a ∈ R, ∃ i : Fin n, i.val < R.card ∧ ρ i = a)
  have hswap : ∀ (ρ : Equiv.Perm (Fin n)) (a b : Fin n), a.val < R.card → b.val < R.card →
      GoodP ρ → GoodP (ρ * Equiv.swap a b) := by
    intro ρ a b ha hb ⟨g1, g2⟩
    have hlt : ∀ i : Fin n, i.val < R.card → (Equiv.swap a b i).val < R.card := by
      intro i hi
      rcases Equiv.swap_apply_eq_iff.mp (rfl : Equiv.swap a b i = Equiv.swap a b i) with _
      by_cases hia : i = a
      · rw [hia, Equiv.swap_apply_left]; exact hb
      · by_cases hib : i = b
        · rw [hib, Equiv.swap_apply_right]; exact ha
        · rw [Equiv.swap_apply_of_ne_of_ne hia hib]; exact hi
    refine ⟨fun i hi => g1 _ (hlt i hi), fun x hx => ?_⟩
    obtain ⟨i, hi, rfl⟩ := g2 x hx
    refine ⟨Equiv.swap a b i, hlt i hi, ?_⟩
    simp
  obtain ⟨ρ0, hρ0⟩ := perm_of_inj_fin hRn (R.orderEmbOfFin rfl) (R.orderEmbOfFin rfl).injective
  have g0 : GoodP ρ0 := by
    refine ⟨fun i hi => ?_, fun a ha => ?_⟩
    · have : i = Fin.castLE hRn ⟨i.val, hi⟩ := Fin.ext rfl
      rw [this, hρ0]
      exact Finset.orderEmbOfFin_mem R rfl _
    · have : a ∈ Set.range (R.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact ha
      obtain ⟨k, rfl⟩ := this
      exact ⟨Fin.castLE hRn k, k.isLt, hρ0 k⟩
  obtain ⟨ρ1, g1, hx⟩ : ∃ ρ1, GoodP ρ1 ∧ (x1 ∈ R → ρ1 i0 = x1) := by
    by_cases hx : x1 ∈ R
    · obtain ⟨i, hi, hix⟩ := g0.2 x1 hx
      exact ⟨ρ0 * Equiv.swap i0 i, hswap ρ0 i0 i h0 hi g0, fun _ => by simp [hix]⟩
    · exact ⟨ρ0, g0, fun h => absurd h hx⟩
  by_cases hy : y1 ∈ R ∧ ρ1 i0 ≠ y1
  · obtain ⟨j, hj, hjy⟩ := g1.2 y1 hy.1
    have hj0 : j ≠ i0 := fun h => hy.2 (h ▸ hjy)
    refine ⟨ρ1 * Equiv.swap i1 j, (hswap ρ1 i1 j h1 hj g1).1, fun h => ?_, fun _ => Or.inr ?_⟩
    · have : Equiv.swap i1 j i0 = i0 := Equiv.swap_apply_of_ne_of_ne h01 (Ne.symm hj0)
      simp only [Equiv.Perm.mul_apply, this]
      exact hx h
    · simp [hjy]
  · refine ⟨ρ1, g1.1, hx, fun h => Or.inl ?_⟩
    by_contra hne
    exact hy ⟨h, hne⟩

/-! ### Rows of a set of cells -/

section Rows

/-- The columns of the cells of `S` in the row `r`. -/
def colset (S : Finset (Cell n)) (r : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun c => (r, c) ∈ S

theorem mem_colset {S : Finset (Cell n)} {r c : Fin n} : c ∈ colset S r ↔ (r, c) ∈ S := by
  simp [colset]

theorem card_colset_le (S : Finset (Cell n)) (r : Fin n) : (colset S r).card ≤ n := by
  simpa using Finset.card_le_univ (colset S r)

theorem card_eq_sum_colset (S : Finset (Cell n)) (R : Finset (Fin n))
    (hsub : ∀ p ∈ S, p.1 ∈ R) : S.card = ∑ r ∈ R, (colset S r).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := R) (fun p hp => hsub p hp)]
  refine Finset.sum_congr rfl fun r _ => ?_
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hpS, hpr⟩ := Finset.mem_filter.mp hp
    rw [mem_colset, ← hpr]
    exact hpS
  · intro p hp q hq h
    obtain ⟨_, hpr⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hqr⟩ := Finset.mem_filter.mp hq
    exact Prod.ext (hpr.trans hqr.symm) h
  · intro c hc
    exact ⟨(r, c), Finset.mem_filter.mpr ⟨mem_colset.mp hc, rfl⟩, rfl⟩

/-- A row with more cells than `X` has a cell outside the columns `X`. -/
theorem exists_col (S : Finset (Cell n)) (r : Fin n) (X : Finset (Fin n))
    (h : X.card < (colset S r).card) : ∃ c, (r, c) ∈ S ∧ c ∉ X := by
  obtain ⟨c, hc, hcX⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact ⟨c, mem_colset.mp hc, hcX⟩

/-- A row with at least `n - 1` cells misses at most one column. -/
theorem exists_almost_full (S : Finset (Cell n)) (r : Fin n) (h : n ≤ (colset S r).card + 1) :
    ∃ cs, ∀ c, c ≠ cs → (r, c) ∈ S := by
  classical
  have hc : ((colset S r)ᶜ).card ≤ 1 := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  by_cases hn : Nonempty (Fin n)
  · obtain ⟨x, hx⟩ := Finset.card_le_one_iff_subset_singleton.mp hc
    refine ⟨x, fun c hcx => ?_⟩
    by_contra hnot
    have : c ∈ (colset S r)ᶜ := Finset.mem_compl.mpr (fun h' => hnot (mem_colset.mp h'))
    exact hcx (Finset.mem_singleton.mp (hx this))
  · exact (hn ⟨r⟩).elim

theorem full_of_card (S : Finset (Cell n)) (r : Fin n) (h : (colset S r).card = n) :
    ∀ c, (r, c) ∈ S := by
  intro c
  have : colset S r = Finset.univ := Finset.eq_univ_of_card _ (by simpa using h)
  exact mem_colset.mp (this ▸ Finset.mem_univ c)

/-- A matching of size `t`, or a cover. -/
theorem emb_diag_or_cover (S : Finset (Cell n)) (t : ℕ) (ht : t ≤ n) :
    Emb (Pdiag t) S ∨
    (∃ A N : Finset (Fin n), (∀ p ∈ S, p.1 ∈ A → p.2 ∈ N) ∧ N.card + n + 1 ≤ A.card + t) := by
  rcases matching_or_cover S t ht with ⟨f, hfS, hrow, hcol⟩ | h
  · left
    obtain ⟨ρ, hρ⟩ := perm_of_inj_fin ht (fun k => (f k).1) hrow
    obtain ⟨γ, hγ⟩ := perm_of_inj_fin ht (fun k => (f k).2) hcol
    refine ⟨ρ, γ, ?_⟩
    rintro ⟨i, j⟩ ⟨hij, hi⟩
    simp only at hij hi
    have e1 : i = Fin.castLE ht ⟨i.val, hi⟩ := Fin.ext rfl
    have e2 : j = Fin.castLE ht ⟨i.val, hi⟩ := Fin.ext hij.symm
    have : (ρ i, γ j) = f ⟨i.val, hi⟩ := by
      conv_lhs => rw [e1, e2, hρ, hγ]
    rw [this]
    exact hfS _
  · exact Or.inr h

end Rows

/-! ### Witnesses in standard position and their transport -/

/-- Indicator matrix of a pattern. -/
def Ind (R : Type*) [CommRing R] (P : Cell n → Prop) [DecidablePred P] : Mn n R :=
  Matrix.of fun i j => if P (i, j) then 1 else 0

theorem Ind_map {F : Type*} [CommRing F] (P : Cell n → Prop) [DecidablePred P] :
    (Ind ℤ P).map (Int.cast : ℤ → F) = Ind F P := by
  ext i j
  by_cases h : P (i, j) <;> simp [Ind, h]

/-- A `2k × 2k` Gram matrix made of two diagonal blocks `B`. -/
def gBlock {k : ℕ} (B : Fin k → Fin k → ℤ) : Fin k ⊕ Fin k → Fin k ⊕ Fin k → ℤ
  | Sum.inl a, Sum.inl b => B a b
  | Sum.inr a, Sum.inr b => B a b
  | _, _ => 0

section Field

variable {F : Type*} [CommRing F]

theorem det_gBlock {k : ℕ} (B : Fin k → Fin k → ℤ) :
    (Matrix.of fun i j => ((gBlock B i j : ℤ) : F)).det
      = (((Matrix.of B).det : ℤ) : F) ^ 2 := by
  have hB : ((Matrix.of fun a b => ((B a b : ℤ) : F)) : Matrix (Fin k) (Fin k) F).det
      = (((Matrix.of B).det : ℤ) : F) := by
    have := RingHom.map_det (Int.castRingHom F) (Matrix.of B)
    rw [eq_intCast] at this
    rw [this]
    rfl
  have : (Matrix.of fun i j => ((gBlock B i j : ℤ) : F))
      = fromBlocks (Matrix.of fun a b => ((B a b : ℤ) : F)) 0 0
          (Matrix.of fun a b => ((B a b : ℤ) : F)) := by
    ext (a | a) (b | b) <;> simp [gBlock]
  rw [this, det_fromBlocks_zero₁₂, hB, pow_two]

variable (ρ γ : Equiv.Perm (Fin n))

/-- The witness matrix in general position. -/
def z0 (P : Cell n → Prop) [DecidablePred P] : Mn n F :=
  ∑ p ∈ Finset.univ.filter P, E (ρ p.1, γ p.2)

theorem z0_submatrix (P : Cell n → Prop) [DecidablePred P] :
    (z0 ρ γ P : Mn n F).submatrix ρ γ = Ind F P := by
  ext i j
  have hiff : ∀ p : Cell n, (p.1 = i ∧ p.2 = j) ↔ p = (i, j) := fun p =>
    ⟨fun h => Prod.ext h.1 h.2, fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩
  simp only [z0, submatrix_apply, Matrix.sum_apply, E_apply, EmbeddingLike.apply_eq_iff_eq, hiff,
    Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and, Ind, Matrix.of_apply]

theorem z0_span (P : Cell n → Prop) [DecidablePred P] (S : Finset (Cell n))
    (hS : ∀ p, P p → (ρ p.1, γ p.2) ∈ S) :
    ∃ c : Cell n → F, (z0 ρ γ P : Mn n F) = ∑ q ∈ S, c q • E q := by
  classical
  set T : Finset (Cell n) := (Finset.univ.filter P).image (fun p => (ρ p.1, γ p.2)) with hT
  have hTS : T ⊆ S := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact hS p (Finset.mem_filter.mp hp).2
  have hinj : Function.Injective (fun p : Cell n => (ρ p.1, γ p.2)) := by
    intro p q h
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    exact Prod.ext h.1 h.2
  refine ⟨fun q => if q ∈ T then 1 else 0, ?_⟩
  have h1 : ∑ q ∈ S, (if q ∈ T then (1 : F) else 0) • (E q : Mn n F)
      = ∑ q ∈ S, if q ∈ T then (E q : Mn n F) else 0 := by
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> simp
  rw [h1, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hTS, hT,
    Finset.sum_image (fun p _ q _ h => hinj h)]
  rfl

theorem sub1 (p : Cell n) (z : Mn n F) :
    Δ p permanent (z.submatrix ρ γ) = Δ (ρ p.1, γ p.2) permanent z :=
  Δ_submatrix ρ γ (permanent_submatrix ρ γ) p z

theorem sub2 (p q : Cell n) (z : Mn n F) :
    Δ p (Δ q permanent) (z.submatrix ρ γ)
      = Δ (ρ p.1, γ p.2) (Δ (ρ q.1, γ q.2) permanent) z :=
  Δ_submatrix ρ γ (sub1 ρ γ q) p z

/-- General-position gradient witness. -/
theorem witness1 (P : Cell n → Prop) [DecidablePred P] (p : Cell n)
    (hw : Δ p permanent (Ind ℤ P) = 1) :
    Δ (ρ p.1, γ p.2) permanent (z0 ρ γ P : Mn n F) = 1 := by
  have h := sub1 ρ γ p (z0 ρ γ P : Mn n F)
  rw [z0_submatrix, ← Ind_map, (isCast_permanent.diff p) (Ind ℤ P), hw] at h
  simpa using h.symm

/-- General-position Hessian witness: transports an integer Gram matrix. -/
theorem witnessG {κ : Type*} (P : Cell n → Prop) [DecidablePred P] (Pc Qc : κ → Cell n)
    (Gz : κ → κ → ℤ) (hG : ∀ i j, Δ (Pc i) (Δ (Qc j) permanent) (Ind ℤ P) = Gz i j)
    (i j : κ) :
    Δ (ρ (Pc i).1, γ (Pc i).2) (Δ (ρ (Qc j).1, γ (Qc j).2) permanent) (z0 ρ γ P : Mn n F)
      = ((Gz i j : ℤ) : F) := by
  have h := sub2 ρ γ (Pc i) (Qc j) (z0 ρ γ P : Mn n F)
  rw [z0_submatrix, ← Ind_map, ((isCast_permanent.diff (Qc j)).diff (Pc i)) (Ind ℤ P), hG] at h
  exact h.symm

end Field

/-! ### Patterns among the pivots of a subspace -/

section Pattern

variable {F : Type*} [Field F] [Infinite F] (K : Submodule F (Mn n F))
  (P : Cell n → Prop) [DecidablePred P] (ρ γ : Equiv.Perm (Fin n))
  (hemb : ∀ p, P p → (ρ p.1, γ p.2) ∈ pivots K)

include hemb in
/-- A gradient witness among the pivots contradicts the vanishing of the gradient on `K`. -/
theorem pattern_grad (hK : ∀ z ∈ K, ∀ p, Δ p permanent z = 0) (p : Cell n)
    (hw : Δ p permanent (Ind ℤ P) = 1) : False := by
  obtain ⟨c, hc⟩ := z0_span (F := F) ρ γ P (pivots K) hemb
  have hgood := (good_permanent (R := F) (n := n)).diff (ρ p.1, γ p.2)
  have h := torus K hgood.poly hgood.hom (fun z hz => hK z hz _) c
  rw [← hc, witness1 ρ γ P p hw] at h
  exact one_ne_zero h

include hemb in
/-- A nonsingular integer Gram matrix at a pattern among the pivots gives a point of `K`
with a nonzero Hessian minor. -/
theorem pattern_minor {κ : Type} [Fintype κ] [DecidableEq κ] (Pc Qc : κ → Cell n)
    (Gz : κ → κ → ℤ) (hG : ∀ i j, Δ (Pc i) (Δ (Qc j) permanent) (Ind ℤ P) = Gz i j)
    (hdet : (Matrix.of fun i j => ((Gz i j : ℤ) : F)).det ≠ 0) :
    ∃ z ∈ K, (Matrix.of fun i j => Δ (ρ (Pc i).1, γ (Pc i).2)
      (Δ (ρ (Qc j).1, γ (Qc j).2) permanent) z).det ≠ 0 := by
  let π : Cell n → Cell n := fun p => (ρ p.1, γ p.2)
  let f : Mn n F → F := fun z =>
    (Matrix.of fun i j => Δ (π (Pc i)) (Δ (π (Qc j)) permanent) z).det
  have hpoly : f ∈ polyAlg n F :=
    det_mem _ (fun i j => ((good_permanent.diff _).diff _).poly)
  have hhom : Hom (∑ i, wt (π (Pc i)) + ∑ j, wt (π (Qc j))) (Wn n * Fintype.card κ) f :=
    det_hom _ _ _ (fun i j => by
      have h := (((good_permanent (R := F) (n := n)).diff (π (Qc j))).diff (π (Pc i))).hom
      rw [show 0 + wt (π (Qc j)) + wt (π (Pc i)) = wt (π (Pc i)) + wt (π (Qc j)) by omega] at h
      exact h)
  obtain ⟨c, hc⟩ := z0_span (F := F) ρ γ P (pivots K) hemb
  have hf0 : f (z0 ρ γ P) ≠ 0 := by
    have hmat : (Matrix.of fun i j => Δ (π (Pc i)) (Δ (π (Qc j)) permanent) (z0 ρ γ P : Mn n F))
        = Matrix.of fun i j => ((Gz i j : ℤ) : F) := by
      ext i j
      exact witnessG ρ γ P Pc Qc Gz hG i j
    show (Matrix.of fun i j =>
      Δ (π (Pc i)) (Δ (π (Qc j)) permanent) (z0 ρ γ P : Mn n F)).det ≠ 0
    rw [hmat]
    exact hdet
  by_contra hall
  push Not at hall
  have := torus K hpoly hhom hall c
  rw [← hc] at this
  exact hf0 this

include hemb in
/-- Transport of the hyperplane condition to the pattern in standard position. -/
theorem pattern_hyperplane (lam : Mn n F →ₗ[F] Mn n F →ₗ[F] F)
    (hlam : ∀ z ∈ K, ∀ y, lam z y = 0 → c3 z y = 0) :
    ∃ ℓ : Mn n F →ₗ[F] F, ∀ y, ℓ y = 0 → c3 (Ind F P) y = 0 := by
  obtain ⟨c, hc⟩ := z0_span (F := F) ρ γ P (pivots K) hemb
  obtain ⟨ℓ, hℓ⟩ := torus_hyperplane K lam hlam c
  rw [← hc] at hℓ
  let ℓ' : Mn n F →ₗ[F] F :=
    { toFun := fun y => ℓ (y.submatrix ρ.symm γ.symm)
      map_add' := fun y y' => by rw [← map_add]; rfl
      map_smul' := fun s y => by rw [RingHom.id_apply, ← map_smul]; rfl }
  refine ⟨ℓ', fun y hy => ?_⟩
  have h := hℓ (y.submatrix ρ.symm γ.symm) hy
  rw [← c3_submatrix ρ γ, z0_submatrix] at h
  have e : (y.submatrix ρ.symm γ.symm).submatrix ρ γ = y := by
    ext i j
    simp
  rw [e] at h
  exact h

end Pattern

end PermN
