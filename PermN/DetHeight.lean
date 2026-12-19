/-
Every symmetric determinantal representation of `det_n` is regular.

The ideal of the partial derivatives of `det_n` is the ideal of the minors of size `n - 1`.
`height_ge_four_of_minors`: every prime ideal containing these minors has height at least `4`.
Proof without localization: let `r` be the largest size of a minor `μ ∉ 𝔭` (so `r ≤ n - 2`),
choose two rows and two columns outside `μ`, and perturb the four cells one at a time in
`(R ⧸ 𝔭)[T₀, …, T₃]`.  The kernels of the four perturbations and of `R → R ⧸ 𝔭` form a strict
chain of five prime ideals; the bordered minors of size `r + 1` separate them.

With the height bound `3` of `PermN/Determinantal.lean` for symmetric matrices this gives
`sdc_det_ge`: for `n ≥ 3` every symmetric representation of `det_n` has size `≥ 4 n + 1`,
and `sdc_det3`: the symmetric determinantal complexity of `det_3` is `13`.
-/
import PermN.DetN
import PermN.Determinantal
import PermN.Matching

open Matrix MvPolynomial

set_option linter.unusedSectionVars false

noncomputable section

namespace PermN.DetN

open PermN

/-! ### Two determinant identities -/

section Ident

variable {R : Type*} [CommRing R]

theorem det_add_smul_E {n : ℕ} (z : Mn n R) (p : Cell n) (u : R) :
    det (z + u • (E p : Mn n R)) = det z + u * det (z.updateRow p.1 (Pi.single p.2 1)) := by
  rw [add_smul_E, det_updateRow_add, det_updateRow_smul, updateRow_eq_self]

/-- Laplace expansion along the last row for a unit last row. -/
theorem det_updateRow_last {r : ℕ} (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) :
    det (M.updateRow (Fin.last r) (Pi.single (Fin.last r) 1))
      = det (M.submatrix Fin.castSucc Fin.castSucc) := by
  have h : (M.updateRow (Fin.last r) (Pi.single (Fin.last r) 1)).submatrix
      (Fin.last r).succAbove (Fin.last r).succAbove = M.submatrix Fin.castSucc Fin.castSucc := by
    ext i j
    simp [Fin.succAbove_last, updateRow_ne (Fin.castSucc_lt_last i).ne]
  rw [det_succ_row _ (Fin.last r), Finset.sum_eq_single (Fin.last r)]
  · rw [h, updateRow_self, Pi.single_eq_same, ← two_mul, pow_mul]
    simp
  · intro j _ hj
    rw [updateRow_self, Pi.single_eq_of_ne hj]
    simp
  · simp

end Ident

/-! ### The generic matrix and its minors -/

section Generic

variable {F : Type*} [Field F] {n : ℕ}

/-- The generic `n × n` matrix over `F[x_{ij}]`. -/
def Xm (n : ℕ) (F : Type*) [Field F] : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) F) :=
  Matrix.of fun i j => X (i, j)

/-! #### Perturbing four cells of a point -/

section Pert

variable {D : Type*} [CommRing D] (ψ : MvPolynomial (Fin n × Fin n) F →+* D)
  (c : Fin 4 → Fin n × Fin n)

/-- The point `ψ` with the first `k` of the four cells `c t` perturbed by `T_t`. -/
def pert (k : ℕ) : MvPolynomial (Fin n × Fin n) F →+* MvPolynomial (Fin 4) D :=
  eval₂Hom ((C : D →+* MvPolynomial (Fin 4) D).comp (ψ.comp C))
    fun ℓ => C (ψ (X ℓ)) + ∑ t : Fin 4, if (t : ℕ) < k ∧ ℓ = c t then X t else 0

theorem pert_X (k : ℕ) (ℓ : Fin n × Fin n) :
    pert ψ c k (X ℓ) = C (ψ (X ℓ)) + ∑ t : Fin 4, if (t : ℕ) < k ∧ ℓ = c t then X t else 0 :=
  eval₂Hom_X' _ _ _

theorem pert_C (k : ℕ) (a : F) : pert ψ c k (C a) = C (ψ (C a)) :=
  eval₂Hom_C _ _ _

theorem pert_zero : pert ψ c 0 = (C : D →+* MvPolynomial (Fin 4) D).comp ψ := by
  apply MvPolynomial.ringHom_ext
  · intro a; rw [pert_C]; rfl
  · intro ℓ; rw [pert_X]; simp

/-- Setting `T_s = 0`. -/
def zeroAt (s : Fin 4) : MvPolynomial (Fin 4) D →+* MvPolynomial (Fin 4) D :=
  eval₂Hom C fun t => if t = s then 0 else X t

theorem zeroAt_comp (s : Fin 4) : (zeroAt s).comp (pert ψ c ((s : ℕ) + 1)) = pert ψ c s := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply, pert_C, pert_C, zeroAt, eval₂Hom_C]
  · intro ℓ
    rw [RingHom.comp_apply, pert_X, pert_X, map_add, map_sum, zeroAt, eval₂Hom_C]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hts : t = s
    · subst hts; split_ifs <;> simp_all
    · have : (t : ℕ) < (s : ℕ) + 1 ↔ (t : ℕ) < s := by
        have : (t : ℕ) ≠ s := fun h => hts (Fin.ext h)
        omega
      split_ifs <;> simp_all [eval₂Hom_X']

theorem ker_pert_le (s : Fin 4) :
    RingHom.ker (pert ψ c ((s : ℕ) + 1)) ≤ RingHom.ker (pert ψ c s) := by
  intro x hx
  rw [RingHom.mem_ker] at hx ⊢
  rw [← zeroAt_comp, RingHom.comp_apply, hx, map_zero]

theorem map_pert_apply (k : ℕ) (i j : Fin n) :
    (Xm n F).map (pert ψ c k) i j
      = C (ψ (X (i, j))) + ∑ t : Fin 4, if (t : ℕ) < k ∧ (i, j) = c t then X t else 0 := by
  rw [map_apply, Xm, of_apply, pert_X]

end Pert

/-- **The chain of five primes.** Every prime ideal that contains the minors of size `r + 1`
of the generic matrix, but not some minor of size `r ≤ n - 2`, has height at least `4`. -/
theorem height_ge_four_aux {D : Type*} [CommRing D] [IsDomain D]
    (ψ : MvPolynomial (Fin n × Fin n) F →+* D) {r : ℕ}
    (hr : r + 2 ≤ n) (f₀ g₀ : Fin r → Fin n) (hf₀ : Function.Injective f₀)
    (hg₀ : Function.Injective g₀) (hμ : ψ (det ((Xm n F).submatrix f₀ g₀)) ≠ 0)
    (hP : ∀ f g : Fin (r + 1) → Fin n, Function.Injective f → Function.Injective g →
      ψ (det ((Xm n F).submatrix f g)) = 0) :
    4 ≤ (RingHom.ker ψ).height := by
  classical
  -- two rows and two columns outside the minor `μ`
  have hcardR : 1 < (Finset.univ.image f₀)ᶜ.card := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ hf₀, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
    omega
  have hcardC : 1 < (Finset.univ.image g₀)ᶜ.card := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ hg₀, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨i₁, hi₁, i₂, hi₂, hi⟩ := Finset.one_lt_card.mp hcardR
  obtain ⟨j₁, hj₁, j₂, hj₂, hj⟩ := Finset.one_lt_card.mp hcardC
  have hrow : ∀ i ∈ (Finset.univ.image f₀)ᶜ, ∀ a, f₀ a ≠ i := fun i hi a h =>
    (Finset.mem_compl.mp hi) (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, h⟩)
  have hcol : ∀ j ∈ (Finset.univ.image g₀)ᶜ, ∀ b, g₀ b ≠ j := fun j hj b h =>
    (Finset.mem_compl.mp hj) (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, h⟩)
  -- the four cells
  obtain ⟨c, hc⟩ : ∃ c : Fin 4 → Fin n × Fin n, c = fun t : Fin 4 =>
      (if (t : ℕ) < 2 then i₁ else i₂, if (t : ℕ) % 2 = 0 then j₁ else j₂) := ⟨_, rfl⟩
  have hc1 : ∀ t, (c t).1 ∈ (Finset.univ.image f₀)ᶜ := by
    intro t; rw [hc]; dsimp only; split_ifs
    exacts [hi₁, hi₂]
  have hc2 : ∀ t, (c t).2 ∈ (Finset.univ.image g₀)ᶜ := by
    intro t; rw [hc]; dsimp only; split_ifs
    exacts [hj₁, hj₂]
  have hcinj : ∀ s t, c t = c s → t = s := by
    intro s t h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    rw [hc] at h1 h2
    dsimp only at h1 h2
    have ht := t.isLt
    have hs := s.isLt
    apply Fin.ext
    by_cases a1 : (t : ℕ) < 2 <;> by_cases a2 : (s : ℕ) < 2 <;>
      by_cases b1 : (t : ℕ) % 2 = 0 <;> by_cases b2 : (s : ℕ) % 2 = 0 <;>
      simp only [a1, a2, b1, b2, if_true, if_false] at h1 h2 <;>
      first | omega | exact absurd h1 hi | exact absurd h1.symm hi | exact absurd h2 hj | exact absurd h2.symm hj
  -- the bordered minors separate the kernels
  have hsep : ∀ s : Fin 4, ∃ g, g ∈ RingHom.ker (pert ψ c s)
      ∧ g ∉ RingHom.ker (pert ψ c ((s : ℕ) + 1)) := by
    intro s
    obtain ⟨rows, hrows⟩ : ∃ rows : Fin (r + 1) → Fin n, rows = Fin.snoc f₀ (c s).1 := ⟨_, rfl⟩
    obtain ⟨cols, hcols⟩ : ∃ cols : Fin (r + 1) → Fin n, cols = Fin.snoc g₀ (c s).2 := ⟨_, rfl⟩
    have hrl : rows (Fin.last r) = (c s).1 := by rw [hrows, Fin.snoc_last]
    have hrc : ∀ a, rows (Fin.castSucc a) = f₀ a := fun a => by rw [hrows, Fin.snoc_castSucc]
    have hcl : cols (Fin.last r) = (c s).2 := by rw [hcols, Fin.snoc_last]
    have hcc : ∀ b, cols (Fin.castSucc b) = g₀ b := fun b => by rw [hcols, Fin.snoc_castSucc]
    have hrinj : Function.Injective rows := by
      intro a b h
      cases a using Fin.lastCases <;> cases b using Fin.lastCases
      · rfl
      · rw [hrl, hrc] at h; exact absurd h.symm (hrow _ (hc1 s) _)
      · rw [hrl, hrc] at h; exact absurd h (hrow _ (hc1 s) _)
      · rw [hrc, hrc] at h; rw [hf₀ h]
    have hcinj' : Function.Injective cols := by
      intro a b h
      cases a using Fin.lastCases <;> cases b using Fin.lastCases
      · rfl
      · rw [hcl, hcc] at h; exact absurd h.symm (hcol _ (hc2 s) _)
      · rw [hcl, hcc] at h; exact absurd h (hcol _ (hc2 s) _)
      · rw [hcc, hcc] at h; rw [hg₀ h]
    have hmeet : ∀ (a b : Fin (r + 1)) (t : Fin 4), (t : ℕ) ≤ s → (rows a, cols b) = c t →
        t = s ∧ a = Fin.last r ∧ b = Fin.last r := by
      intro a b t _ h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only at h1 h2
      have ha : a = Fin.last r := by
        cases a using Fin.lastCases with
        | last => rfl
        | cast a => rw [hrc] at h1; exact absurd h1 (hrow _ (hc1 t) a)
      have hb : b = Fin.last r := by
        cases b using Fin.lastCases with
        | last => rfl
        | cast b => rw [hcc] at h2; exact absurd h2 (hcol _ (hc2 t) b)
      subst ha hb
      rw [hrl] at h1
      rw [hcl] at h2
      exact ⟨hcinj s t (Prod.ext h1.symm h2.symm), rfl, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M : Mn (r + 1) (MvPolynomial (Fin 4) D),
        M = ((Xm n F).map ((C : D →+* MvPolynomial (Fin 4) D).comp ψ)).submatrix rows cols :=
      ⟨_, rfl⟩
    have hMs : ((Xm n F).map (pert ψ c s)).submatrix rows cols = M := by
      rw [hM]
      ext a b
      rw [submatrix_apply, submatrix_apply, map_pert_apply, Finset.sum_eq_zero, add_zero]
      · rfl
      · intro t _
        rw [if_neg]
        rintro ⟨hts, h⟩
        exact absurd (hmeet a b t hts.le h).1 (Fin.ne_of_lt (Fin.lt_def.mpr hts))
    have hXm : ∀ i j, (Xm n F).map ((C : D →+* MvPolynomial (Fin 4) D).comp ψ) i j
        = C (ψ (X (i, j))) := fun i j => by
      rw [map_apply, Xm, of_apply, RingHom.comp_apply]
    have hMs1 : ((Xm n F).map (pert ψ c ((s : ℕ) + 1))).submatrix rows cols
        = M + (X s : MvPolynomial (Fin 4) D) • (E (Fin.last r, Fin.last r) : Mn (r + 1) _) := by
      rw [hM]
      refine Matrix.ext fun a b => ?_
      rw [submatrix_apply, map_pert_apply, Matrix.add_apply, Matrix.smul_apply, E_apply,
        smul_eq_mul, submatrix_apply, hXm, add_right_inj]
      rw [Finset.sum_eq_single s]
      · by_cases hab : a = Fin.last r ∧ b = Fin.last r
        · obtain ⟨rfl, rfl⟩ := hab
          rw [hrl, hcl]
          simp
        · have h1 : ¬ ((s : ℕ) < (s : ℕ) + 1 ∧ (rows a, cols b) = c s) := fun h =>
            hab (hmeet a b s le_rfl h.2).2
          have h2 : ¬ (Fin.last r = a ∧ Fin.last r = b) := fun h => hab ⟨h.1.symm, h.2.symm⟩
          rw [if_neg h1, if_neg h2, mul_zero]
      · intro t _ hts
        rw [if_neg]
        rintro ⟨ht, h⟩
        exact hts (hmeet a b t (by omega) h).1
      · simp
    have hdetM : det M = C (ψ (det ((Xm n F).submatrix rows cols))) := by
      rw [hM, ← RingHom.comp_apply, RingHom.map_det, RingHom.mapMatrix_apply]
      rfl
    have hdetM' : det (M.submatrix Fin.castSucc Fin.castSucc)
        = C (ψ (det ((Xm n F).submatrix f₀ g₀))) := by
      rw [← RingHom.comp_apply, RingHom.map_det, RingHom.mapMatrix_apply]
      congr 1
      rw [hM]
      ext a b
      rw [submatrix_apply, submatrix_apply, hrc, hcc, map_apply, map_apply, submatrix_apply]
    have hψg : ψ (det ((Xm n F).submatrix rows cols)) = 0 := hP rows cols hrinj hcinj'
    refine ⟨det ((Xm n F).submatrix rows cols), ?_, ?_⟩
    · rw [RingHom.mem_ker, RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map, hMs,
        hdetM, hψg, map_zero]
    · rw [RingHom.mem_ker, RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map, hMs1,
        det_add_smul_E, hdetM, hψg, map_zero, zero_add, det_updateRow_last, hdetM']
      refine mul_ne_zero (X_ne_zero _) ?_
      rw [Ne, map_eq_zero_iff _ (C_injective _ _)]
      exact hμ
  -- the chain of prime ideals
  have hlt : ∀ s : Fin 4, RingHom.ker (pert ψ c ((s : ℕ) + 1)) < RingHom.ker (pert ψ c s) := by
    intro s
    obtain ⟨g, hg, hg'⟩ := hsep s
    exact lt_of_le_of_ne (ker_pert_le ψ c s) fun h => hg' (by rw [h]; exact hg)
  haveI : ∀ k, (RingHom.ker (pert ψ c k)).IsPrime := fun k => RingHom.ker_isPrime _
  have step : ∀ s : Fin 4, (RingHom.ker (pert ψ c ((s : ℕ) + 1))).height + 1
      ≤ (RingHom.ker (pert ψ c s)).height := fun s =>
    Ideal.height_add_one_le_of_lt_of_isPrime (hlt s)
  have hker0 : RingHom.ker (pert ψ c 0) = RingHom.ker ψ := by
    rw [pert_zero, RingHom.ker_comp_of_injective _ (C_injective _ _)]
  have e0 := step 0
  have e1 := step 1
  have e2 := step 2
  have e3 := step 3
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_add] at e0 e1 e2 e3
  have e3' : (RingHom.ker (pert ψ c 4)).height + 1 ≤ (RingHom.ker (pert ψ c 3)).height := e3
  rw [hker0] at e0
  calc (4 : ℕ∞) = 0 + 1 + 1 + 1 + 1 := by norm_num
    _ ≤ (RingHom.ker (pert ψ c 4)).height + 1 + 1 + 1 + 1 := by gcongr; exact bot_le
    _ ≤ (RingHom.ker (pert ψ c 3)).height + 1 + 1 + 1 := by gcongr
    _ ≤ (RingHom.ker (pert ψ c 2)).height + 1 + 1 := by gcongr
    _ ≤ (RingHom.ker (pert ψ c 1)).height + 1 := by gcongr
    _ ≤ (RingHom.ker ψ).height := e0

theorem height_ge_four (𝔭 : Ideal (MvPolynomial (Fin n × Fin n) F)) [𝔭.IsPrime] {r : ℕ}
    (hr : r + 2 ≤ n) (f₀ g₀ : Fin r → Fin n) (hf₀ : Function.Injective f₀)
    (hg₀ : Function.Injective g₀) (hμ : det ((Xm n F).submatrix f₀ g₀) ∉ 𝔭)
    (hP : ∀ f g : Fin (r + 1) → Fin n, Function.Injective f → Function.Injective g →
      det ((Xm n F).submatrix f g) ∈ 𝔭) :
    4 ≤ 𝔭.height := by
  have h := height_ge_four_aux (Ideal.Quotient.mk 𝔭) hr f₀ g₀ hf₀ hg₀
    (fun h => hμ (Ideal.Quotient.eq_zero_iff_mem.mp h))
    (fun f g hf hg => Ideal.Quotient.eq_zero_iff_mem.mpr (hP f g hf hg))
  rwa [Ideal.mk_ker] at h

/-- **Height bound for the minors of size `n - 1`.** -/
theorem height_ge_four_of_minors (hn : 2 ≤ n) (𝔭 : Ideal (MvPolynomial (Fin n × Fin n) F))
    [𝔭.IsPrime]
    (h : ∀ f g : Fin (n - 1) → Fin n, Function.Injective f → Function.Injective g →
      det ((Xm n F).submatrix f g) ∈ 𝔭) :
    4 ≤ 𝔭.height := by
  classical
  let P : ℕ → Prop := fun k => ∀ f g : Fin k → Fin n, Function.Injective f →
    Function.Injective g → det ((Xm n F).submatrix f g) ∈ 𝔭
  have hex : ∃ k, P k := ⟨n - 1, h⟩
  have hP0 : ¬ P 0 := by
    intro h0
    have := h0 Fin.elim0 Fin.elim0 (fun a => a.elim0) (fun a => a.elim0)
    rw [det_isEmpty] at this
    exact (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).mpr this)
  set k₀ := Nat.find hex with hk₀
  have hk₀P : P k₀ := Nat.find_spec hex
  have hk₀le : k₀ ≤ n - 1 := Nat.find_min' hex h
  have hk₀pos : k₀ ≠ 0 := fun h0 => hP0 (h0 ▸ hk₀P)
  obtain ⟨r, hr⟩ : ∃ r, k₀ = r + 1 := ⟨k₀ - 1, by omega⟩
  have hnot : ¬ P r := Nat.find_min hex (by omega)
  simp only [P, not_forall] at hnot
  obtain ⟨f₀, g₀, hf₀, hg₀, hμ⟩ := hnot
  exact height_ge_four 𝔭 (by omega) f₀ g₀ hf₀ hg₀ hμ (hr ▸ hk₀P)

/-- The minors of size `n - 1` lie in every ideal that contains the partial derivatives of
`det_n`. -/
theorem minor_mem {m : ℕ} (𝔭 : Ideal (MvPolynomial (Fin (m + 1) × Fin (m + 1)) F))
    (hder : ∀ ℓ, pderiv ℓ (Xm (m + 1) F).det ∈ 𝔭) (f g : Fin m → Fin (m + 1))
    (hf : Function.Injective f) (hg : Function.Injective g) :
    det ((Xm (m + 1) F).submatrix f g) ∈ 𝔭 := by
  classical
  obtain ⟨ρ, hρ⟩ := perm_of_inj_fin (by omega) f hf
  obtain ⟨γ, hγ⟩ := perm_of_inj_fin (by omega) g hg
  set Y := (Xm (m + 1) F).submatrix ρ γ with hY
  -- `det Y = ± det X`
  have hYdet : pderiv (ρ (Fin.last m), γ (Fin.last m)) Y.det ∈ 𝔭 := by
    have e : Y = ((Xm (m + 1) F).submatrix ρ id).submatrix id γ := rfl
    rw [e, det_permute', det_permute]
    rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with h1 | h1 <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign γ) with h2 | h2 <;>
      simp [h1, h2, hder]
  -- the derivative of `det Y` in the direction of its last cell
  have hD : pderiv (ρ (Fin.last m), γ (Fin.last m)) Y.det
      = det (Y.updateRow (Fin.last m) (Pi.single (Fin.last m) 1)) := by
    rw [PermN.Det.deriv_det_eq_sum, Finset.sum_eq_single (Fin.last m)]
    · congr 2
      funext j
      simp only [hY, Xm, submatrix_apply, of_apply, pderiv_X, Pi.single_apply, Prod.ext_iff,
        ρ.injective.eq_iff, γ.injective.eq_iff]
      by_cases hj : j = Fin.last m <;> simp [hj]
    · intro k _ hk
      apply det_eq_zero_of_row_eq_zero k
      intro j
      simp only [updateRow_self, hY, Xm, submatrix_apply, of_apply, pderiv_X, Pi.single_apply,
        Prod.ext_iff, ρ.injective.eq_iff]
      simp [hk]
    · simp
  rw [hD, det_updateRow_last] at hYdet
  have e : Y.submatrix Fin.castSucc Fin.castSucc = (Xm (m + 1) F).submatrix f g := by
    ext a b
    have ha : ρ (Fin.castSucc a) = f a := hρ a
    have hb : γ (Fin.castSucc b) = g b := hγ b
    simp [hY, ha, hb]
  rwa [e] at hYdet

end Generic

/-! ### Representations by matrices of polynomials -/

section Rep

variable {F : Type*} [Field F] {n : ℕ}

/-- The matrix of polynomials `A₀ + ∑ x_ℓ A₁(E_ℓ)`. -/
def polyMat {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : Mn n F →ₗ[F] Matrix (Fin m) (Fin m) F) :
    Matrix (Fin m) (Fin m) (MvPolynomial (Fin n × Fin n) F) :=
  Matrix.of fun a b => C (A₀ a b) + ∑ ℓ, X ℓ * C (A₁ (E ℓ) a b)

theorem polyMat_eval {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) F)
    (A₁ : Mn n F →ₗ[F] Matrix (Fin m) (Fin m) F) (v : Fin n × Fin n → F) :
    (polyMat A₀ A₁).map (eval v) = A₀ + A₁ (Matrix.of fun i j => v (i, j)) := by
  have hv : (Matrix.of fun i j => v (i, j) : Mn n F) = ∑ ℓ, v ℓ • (E ℓ : Mn n F) := by
    ext i j
    simp only [E_apply, Matrix.sum_apply, Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, of_apply]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · simp
    · intro a _ ha; rw [Finset.sum_eq_zero]; intro b _; simp [ha]
    · simp
  rw [hv, map_sum]
  ext a b
  simp [polyMat, Matrix.sum_apply]

theorem Xm_eval (v : Fin n × Fin n → F) :
    (Xm n F).map (eval v) = Matrix.of fun i j => v (i, j) := by
  ext i j
  simp [Xm]

theorem polyMat_det [Infinite F] {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) F)
    (A₁ : Mn n F →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hdet : ∀ X, (A₀ + A₁ X).det = X.det) : (polyMat A₀ A₁).det = (Xm n F).det := by
  apply MvPolynomial.funext
  intro v
  rw [RingHom.map_det, RingHom.mapMatrix_apply, polyMat_eval, hdet, RingHom.map_det,
    RingHom.mapMatrix_apply, Xm_eval]

theorem polyMat_const {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) F)
    (A₁ : Mn n F →ₗ[F] Matrix (Fin m) (Fin m) F) :
    (polyMat A₀ A₁).map constantCoeff = A₀ := by
  ext a b
  simp [polyMat]

theorem polyMat_symm {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) F)
    (A₁ : Mn n F →ₗ[F] Matrix (Fin m) (Fin m) F) (hsym₀ : A₀ᵀ = A₀)
    (hsym₁ : ∀ X, (A₁ X)ᵀ = A₁ X) : (polyMat A₀ A₁)ᵀ = polyMat A₀ A₁ := by
  refine Matrix.ext fun a b => ?_
  simp only [transpose_apply, polyMat, Matrix.of_apply]
  rw [show A₀ b a = A₀ a b from congrFun (congrFun hsym₀ a) b]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [show A₁ (E ℓ) b a = A₁ (E ℓ) a b from congrFun (congrFun (hsym₁ _) a) b]

/-- **Every symmetric representation of `det_n` is regular** (`n ≥ 2`). -/
theorem regular_of_symm_rep [Infinite F] (h2 : (2 : F) ≠ 0) (hn : 2 ≤ n) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : Mn n F →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ X, (A₁ X)ᵀ = A₁ X)
    (hdet : ∀ X, (A₀ + A₁ X).det = X.det) : A₀.rank + 1 = m := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hlt : A₀.rank < m := by
    apply PermN.rank_lt_of_det_eq_zero
    have := hdet 0
    rw [map_zero, add_zero] at this
    rw [this]
    exact det_eq_zero_of_row_eq_zero (0 : Fin (k + 1)) (fun _ => rfl)
  by_contra hne
  have hrank : ((polyMat A₀ A₁).map constantCoeff).rank + 2 ≤ m := by
    rw [polyMat_const]; omega
  obtain ⟨𝔭, hp, hht, hder⟩ :=
    PermN.Det.corank_two_height_symm h2 _ (polyMat_symm A₀ A₁ hsym₀ hsym₁) hrank
  rw [polyMat_det A₀ A₁ hdet] at hder
  have h4 := height_ge_four_of_minors (n := k + 1) (by omega) 𝔭
    (fun f g hf hg => minor_mem 𝔭 hder f g hf hg)
  have := h4.trans hht
  norm_num at this

/-- **Symmetric lower bound without regularity.** For `n ≥ 3`, every determinantal
representation of `det_n` by symmetric matrices over an infinite field with `2 ≠ 0` has size
at least `4 n + 1`. -/
theorem sdc_det_ge [Infinite F] (h2 : (2 : F) ≠ 0) (hn : 3 ≤ n) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : Mn n F →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ X, (A₁ X)ᵀ = A₁ X)
    (hdet : ∀ X, (A₀ + A₁ X).det = X.det) : 4 * n + 1 ≤ m :=
  rsdc_det_ge h2 hn A₀ A₁ hsym₀ hsym₁ hdet
    (regular_of_symm_rep h2 (by omega) A₀ A₁ hsym₀ hsym₁ hdet)

/-- **The symmetric determinantal complexity of `det_3` is `13`** over every infinite field
with `2 ≠ 0`: there is a symmetric representation of size `13`, and every symmetric
representation has size at least `13`. -/
theorem sdc_det3 [Infinite F] (h2 : (2 : F) ≠ 0) :
    (∃ (A₀ : Matrix (Fin 13) (Fin 13) F) (A₁ : Mn 3 F →ₗ[F] Matrix (Fin 13) (Fin 13) F),
      A₀ᵀ = A₀ ∧ (∀ X, (A₁ X)ᵀ = A₁ X) ∧ (∀ X, (A₀ + A₁ X).det = X.det)) ∧
    ∀ {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : Mn 3 F →ₗ[F] Matrix (Fin m) (Fin m) F),
      A₀ᵀ = A₀ → (∀ X, (A₁ X)ᵀ = A₁ X) → (∀ X, (A₀ + A₁ X).det = X.det) → 13 ≤ m := by
  refine ⟨?_, fun A₀ A₁ hsym₀ hsym₁ hdet => sdc_det_ge h2 le_rfl A₀ A₁ hsym₀ hsym₁ hdet⟩
  obtain ⟨A₀, A₁, h0, h1, hd, -⟩ := rsdc_det3_le h2
  exact ⟨A₀, A₁, h0, h1, hd⟩

end Rep

end PermN.DetN
