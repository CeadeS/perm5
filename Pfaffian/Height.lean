/-
Every determinantal representation of the Pfaffian is regular.

`height_ge_six_of_subpf`: every prime ideal of `F[x_e]` that contains all Pfaffians of size
`2 n - 2` of the generic skew-symmetric `2 n × 2 n` matrix has height at least `6`.
Proof without localization: let `2 r` be the largest size of a sub-Pfaffian `pf_{R₀} ∉ 𝔭`
(so `r ≤ n - 2`), choose four vertices outside `R₀`, and perturb the six edges between them
one at a time in `(F[x] ⧸ 𝔭)[T₀, …, T₅]`.  The kernels of the six perturbations and of
`F[x] → F[x] ⧸ 𝔭` form a strict chain of seven prime ideals; the sub-Pfaffians on
`R₀ ∪ {a, b}` separate them (`pfOn_line`).

The partial derivatives of the Pfaffian are, up to sign, the sub-Pfaffians of size `2 n - 2`
(`pderiv_pf`).  With the height bounds `4` (general) and `3` (symmetric) of
`PermN/Determinantal.lean` this gives `regular_of_rep` and `regular_of_symm_rep`: every
representation of `pf_{2n}` (`n ≥ 2`) as a determinant of an affine matrix is regular, with
or without symmetry.
-/
import Pfaffian.Basic
import PermN.Determinantal

open MvPolynomial Finset

set_option linter.unusedSectionVars false

noncomputable section

namespace Pfaffian

open Hafnian

variable {F : Type*} [Field F] {m : ℕ}

/-- The generic edge weights `x_e`. -/
def Xe (m : ℕ) (F : Type*) [Field F] : Edge m → MvPolynomial (Edge m) F := fun e => X e

/-! ### Perturbing six edges of a point -/

section Pert

variable {D : Type*} [CommRing D] (ψ : MvPolynomial (Edge m) F →+* D) (c : Fin 6 → Edge m)

/-- The point `ψ` with the first `k` of the six edges `c t` perturbed by `T_t`. -/
def pert (k : ℕ) : MvPolynomial (Edge m) F →+* MvPolynomial (Fin 6) D :=
  eval₂Hom ((C : D →+* MvPolynomial (Fin 6) D).comp (ψ.comp C))
    fun e => C (ψ (X e)) + ∑ t : Fin 6, if (t : ℕ) < k ∧ e = c t then X t else 0

theorem pert_X (k : ℕ) (e : Edge m) :
    pert ψ c k (X e) = C (ψ (X e)) + ∑ t : Fin 6, if (t : ℕ) < k ∧ e = c t then X t else 0 :=
  eval₂Hom_X' _ _ _

theorem pert_C (k : ℕ) (a : F) : pert ψ c k (C a) = C (ψ (C a)) :=
  eval₂Hom_C _ _ _

theorem pert_zero : pert ψ c 0 = (C : D →+* MvPolynomial (Fin 6) D).comp ψ := by
  apply MvPolynomial.ringHom_ext
  · intro a; rw [pert_C]; rfl
  · intro e; rw [pert_X]; simp

/-- Setting `T_s = 0`. -/
def zeroAt (s : Fin 6) : MvPolynomial (Fin 6) D →+* MvPolynomial (Fin 6) D :=
  eval₂Hom C fun t => if t = s then 0 else X t

theorem zeroAt_comp (s : Fin 6) : (zeroAt s).comp (pert ψ c ((s : ℕ) + 1)) = pert ψ c s := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply, pert_C, pert_C, zeroAt, eval₂Hom_C]
  · intro e
    rw [RingHom.comp_apply, pert_X, pert_X, map_add, map_sum, zeroAt, eval₂Hom_C]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hts : t = s
    · subst hts; split_ifs <;> simp_all
    · have : (t : ℕ) < (s : ℕ) + 1 ↔ (t : ℕ) < s := by
        have : (t : ℕ) ≠ s := fun h => hts (Fin.ext h)
        omega
      split_ifs <;> simp_all

theorem ker_pert_le (s : Fin 6) :
    RingHom.ker (pert ψ c ((s : ℕ) + 1)) ≤ RingHom.ker (pert ψ c s) := by
  intro x hx
  rw [RingHom.mem_ker] at hx ⊢
  rw [← zeroAt_comp, RingHom.comp_apply, hx, map_zero]

end Pert

/-- The six edges of the complete graph on `Fin 4`. -/
def edges4 : Fin 6 ≃ Edge 4 := (Fintype.equivFinOfCardEq (by decide)).symm

/-- **The chain of seven primes.** -/
theorem height_ge_six_aux {D : Type*} [CommRing D] [IsDomain D]
    (ψ : MvPolynomial (Edge m) F →+* D) (R₀ : Finset (Fin m)) (hR : R₀.card + 4 ≤ m)
    (hμ : ψ (pfOn R₀ (Xe m F)) ≠ 0)
    (hP : ∀ R : Finset (Fin m), R.card = R₀.card + 2 → ψ (pfOn R (Xe m F)) = 0) :
    6 ≤ (RingHom.ker ψ).height := by
  classical
  -- four vertices outside `R₀` and the six edges between them
  obtain ⟨Q, hQ, hQc⟩ := Finset.exists_subset_card_eq (s := R₀ᶜ) (n := 4)
    (by rw [Finset.card_compl, Fintype.card_fin]; omega)
  set q : Fin 4 ↪o Fin m := Q.orderEmbOfFin hQc with hqdef
  set c : Fin 6 → Edge m := fun t => edgeEmb q (edges4 t) with hcdef
  have hcQ : ∀ t, ends (c t) ⊆ Q := fun t v hv => by
    have := ends_edgeEmb_subset q (edges4 t) hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp this
    exact Finset.orderEmbOfFin_mem Q hQc i
  have hcinj : Function.Injective c := fun s t h =>
    edges4.injective ((edgeEmb q).injective h)
  have hdisj : ∀ t, Disjoint R₀ (ends (c t)) := fun t => by
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact (Finset.mem_compl.mp (hQ (hcQ t hv'))) hv
  set T : Fin 6 → Finset (Fin m) := fun s => R₀ ∪ ends (c s) with hTdef
  have hTcard : ∀ s, (T s).card = R₀.card + 2 := fun s => by
    rw [hTdef, Finset.card_union_of_disjoint (hdisj s), card_ends]
  have hsub : ∀ s t, ends (c t) ⊆ T s → t = s := by
    intro s t h
    have h' : ends (c t) ⊆ ends (c s) := by
      intro v hv
      rcases Finset.mem_union.mp (h hv) with hv0 | hv1
      · exact absurd hv0 (Finset.mem_compl.mp (hQ (hcQ t hv)))
      · exact hv1
    have heq : ends (c t) = ends (c s) :=
      Finset.eq_of_subset_of_card_le h' (by rw [card_ends, card_ends])
    exact hcinj (ends_injective heq)
  have hTs : ∀ s, ends (c s) ⊆ T s := fun s => Finset.subset_union_right
  have hTsd : ∀ s, T s \ ends (c s) = R₀ := fun s =>
    Finset.union_sdiff_cancel_right (hdisj s)
  -- the sub-Pfaffians separate the kernels
  set base : Edge m → MvPolynomial (Fin 6) D := fun e => C (ψ (X e)) with hbase
  have hbaseOn : ∀ R, pfOn R base = C (ψ (pfOn R (Xe m F))) := fun R => by
    rw [← RingHom.comp_apply, map_pfOn]
    rfl
  have hsep : ∀ s : Fin 6, ∃ g, g ∈ RingHom.ker (pert ψ c s)
      ∧ g ∉ RingHom.ker (pert ψ c ((s : ℕ) + 1)) := by
    intro s
    refine ⟨pfOn (T s) (Xe m F), ?_, ?_⟩
    · rw [RingHom.mem_ker, map_pfOn]
      have : pfOn (T s) (fun e => pert ψ c s (Xe m F e)) = pfOn (T s) base := by
        refine pfOn_congr _ fun e he => ?_
        rw [Xe, pert_X, Finset.sum_eq_zero, add_zero]
        intro t _
        rw [if_neg]
        rintro ⟨hts, rfl⟩
        exact absurd (hsub s t he) (fun h => by rw [h] at hts; exact lt_irrefl _ hts)
      rw [this, hbaseOn, hP _ (hTcard s), map_zero]
    · rw [RingHom.mem_ker, map_pfOn]
      have : pfOn (T s) (fun e => pert ψ c ((s : ℕ) + 1) (Xe m F e))
          = pfOn (T s) (base + (X s : MvPolynomial (Fin 6) D) • Pi.single (c s) 1) := by
        refine pfOn_congr _ fun e he => ?_
        rw [Xe, pert_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_right_inj,
          Finset.sum_eq_single s]
        · by_cases hes : e = c s
          · subst hes; simp
          · simp [hes]
        · intro t _ hts
          rw [if_neg]
          rintro ⟨-, rfl⟩
          exact hts (hsub s t he)
        · simp
      rw [this, pfOn_line _ _ (hTs s), hbaseOn, hP _ (hTcard s), map_zero, zero_add, hTsd,
        hbaseOn]
      refine mul_ne_zero (X_ne_zero _) (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr
        one_ne_zero)) ?_)
      rw [Ne, map_eq_zero_iff _ (C_injective _ _)]
      exact hμ
  -- the chain of prime ideals
  have hlt : ∀ s : Fin 6, RingHom.ker (pert ψ c ((s : ℕ) + 1)) < RingHom.ker (pert ψ c s) := by
    intro s
    obtain ⟨g, hg, hg'⟩ := hsep s
    exact lt_of_le_of_ne (ker_pert_le ψ c s) fun h => hg' (by rw [h]; exact hg)
  have : ∀ k, (RingHom.ker (pert ψ c k)).IsPrime := fun k => RingHom.ker_isPrime _
  have step : ∀ s : Fin 6, (RingHom.ker (pert ψ c ((s : ℕ) + 1))).height + 1
      ≤ (RingHom.ker (pert ψ c s)).height := fun s =>
    Ideal.height_add_one_le_of_lt_of_isPrime (hlt s)
  have hker0 : RingHom.ker (pert ψ c 0) = RingHom.ker ψ := by
    rw [pert_zero, RingHom.ker_comp_of_injective _ (C_injective _ _)]
  have e0 : (RingHom.ker (pert ψ c 1)).height + 1 ≤ (RingHom.ker ψ).height := by
    have := step 0
    simp only [Fin.val_zero, zero_add] at this
    rwa [hker0] at this
  have e1 : (RingHom.ker (pert ψ c 2)).height + 1 ≤ (RingHom.ker (pert ψ c 1)).height := step 1
  have e2 : (RingHom.ker (pert ψ c 3)).height + 1 ≤ (RingHom.ker (pert ψ c 2)).height := step 2
  have e3 : (RingHom.ker (pert ψ c 4)).height + 1 ≤ (RingHom.ker (pert ψ c 3)).height := step 3
  have e4 : (RingHom.ker (pert ψ c 5)).height + 1 ≤ (RingHom.ker (pert ψ c 4)).height := step 4
  have e5 : (RingHom.ker (pert ψ c 6)).height + 1 ≤ (RingHom.ker (pert ψ c 5)).height := step 5
  calc (6 : ℕ∞) = 0 + 1 + 1 + 1 + 1 + 1 + 1 := by norm_num
    _ ≤ (RingHom.ker (pert ψ c 6)).height + 1 + 1 + 1 + 1 + 1 + 1 := by gcongr; exact bot_le
    _ ≤ (RingHom.ker (pert ψ c 5)).height + 1 + 1 + 1 + 1 + 1 := by gcongr
    _ ≤ (RingHom.ker (pert ψ c 4)).height + 1 + 1 + 1 + 1 := by gcongr
    _ ≤ (RingHom.ker (pert ψ c 3)).height + 1 + 1 + 1 := by gcongr
    _ ≤ (RingHom.ker (pert ψ c 2)).height + 1 + 1 := by gcongr
    _ ≤ (RingHom.ker (pert ψ c 1)).height + 1 := by gcongr
    _ ≤ (RingHom.ker ψ).height := e0

/-- **Height bound for the sub-Pfaffians of size `2 n - 2`.** -/
theorem height_ge_six_of_subpf {n : ℕ} (hn : 2 ≤ n) (𝔭 : Ideal (MvPolynomial (Edge (2 * n)) F))
    [𝔭.IsPrime]
    (h : ∀ R : Finset (Fin (2 * n)), R.card + 2 = 2 * n → pfOn R (Xe (2 * n) F) ∈ 𝔭) :
    6 ≤ 𝔭.height := by
  classical
  let P : ℕ → Prop := fun j => ∀ R : Finset (Fin (2 * n)), R.card = 2 * j →
    pfOn R (Xe (2 * n) F) ∈ 𝔭
  have hex : ∃ j, P j := ⟨n - 1, fun R hR => h R (by omega)⟩
  have hP0 : ¬ P 0 := by
    intro h0
    have := h0 ∅ (by simp)
    rw [pfOn_empty] at this
    exact (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).mpr this)
  set j₀ := Nat.find hex with hj₀
  have hj₀P : P j₀ := Nat.find_spec hex
  have hj₀le : j₀ ≤ n - 1 := Nat.find_min' hex (fun R hR => h R (by omega))
  have hj₀pos : j₀ ≠ 0 := fun h0 => hP0 (h0 ▸ hj₀P)
  obtain ⟨r, hr⟩ : ∃ r, j₀ = r + 1 := ⟨j₀ - 1, by omega⟩
  have hnot : ¬ P r := Nat.find_min hex (by omega)
  simp only [P, not_forall] at hnot
  obtain ⟨R₀, hR₀, hμ⟩ := hnot
  have h6 := height_ge_six_aux (Ideal.Quotient.mk 𝔭) R₀ (by omega)
    (fun h' => hμ (Ideal.Quotient.eq_zero_iff_mem.mp h'))
    (fun R hR => Ideal.Quotient.eq_zero_iff_mem.mpr (hj₀P R (by omega)))
  rwa [Ideal.mk_ker] at h6

/-! ### The partial derivatives -/

theorem deriv_prod_zero {R A : Type*} [CommRing R] [CommRing A] [Algebra A R]
    (D : Derivation A R R) {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → R)
    (h : ∀ i ∈ s, D (f i) = 0) : D (∏ i ∈ s, f i) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, h a (Finset.mem_insert_self _ _),
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))]
    simp

theorem pderiv_pfOn_zero (e₀ : Edge m) (R : Finset (Fin m)) (Y : Edge m → MvPolynomial (Edge m) F)
    (h : ∀ e : Edge m, ends e ⊆ R → pderiv e₀ (Y e) = 0) : pderiv e₀ (pfOn R Y) = 0 := by
  classical
  rw [pfOn, map_sum]
  refine Finset.sum_eq_zero fun A hA => ?_
  rw [Derivation.leibniz, deriv_prod_zero _ _ _ fun e he => h e ((mem_PMs.mp hA).1 e he)]
  simp

/-- The partial derivative of the Pfaffian in the direction `e₀` is a sub-Pfaffian. -/
theorem pderiv_pfOn (e₀ : Edge m) :
    pderiv e₀ (pfOn univ (Xe m F))
      = (-1) ^ between (univ \ ends e₀) e₀ * pfOn (univ \ ends e₀) (Xe m F) := by
  classical
  rw [pfOn_expand univ e₀ (Finset.subset_univ _), map_add,
    pderiv_pfOn_zero e₀ univ _ (fun e _ => by
      by_cases he : e = e₀
      · subst he; simp
      · simp [Xe, pderiv_X, he]),
    zero_add, Derivation.leibniz, Derivation.leibniz,
    pderiv_pfOn_zero e₀ _ _ (fun e he => by
      have hne : e ≠ e₀ := by
        rintro rfl
        exact (Finset.mem_sdiff.mp (he (mem_ends.mpr (Or.inl rfl)))).2
          (mem_ends.mpr (Or.inl rfl))
      simp [Xe, pderiv_X, hne])]
  simp [Xe, mul_comm]

end Pfaffian
