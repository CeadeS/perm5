import EpRigidity.Proofs.M.Reduction
import EpRigidity.Proofs.M.OSL

/-!
# Extension of Theorem M: bottom gates that read `t` linear forms of `x`

Theorem 3.3 of arXiv:2612.00720 allows bottom gates `G(⟨u,x⟩ + ⟨v,y⟩)` (one bounded-weight linear
form of `x`; by Remark 3.5 any function `G(⟨u,x⟩, y)`).  Here a gate is any function
`G(⟨u₁,x⟩, …, ⟨u_t,x⟩, y)` with `u_l ∈ {-w,…,w}^k` and arbitrary dependence on `y`.  The only change
is Lemma 3.10: a product of `≤ D` such gates depends on `x` through the counts on a labeling with
`≤ (2w+1)^{D t}` blocks.  The one-sided lemma `OSL` and the rest of the proof are used unchanged, so
`MOD_m ∘ G_t` circuits computing `IP_q` (`gcd(m,q) = 1`) need `s + 1 ≥ exp(ε k / D)` with
`ε = 1/(C₀ c⁸ q)`, `c = (2w+1)^{D t}`.  This is `2^{Ω(k)}` for fixed `t`, and nontrivial while
`t = o(log k)`.
-/

open Finset MvPolynomial

namespace EpRigidity

/-- A bottom gate reading `t` linear forms of `x` with weights in `{-w,…,w}`, and `y` arbitrarily. -/
structure MGate (k w t : ℕ) where
  /-- the `x`-weights of the `t` forms -/
  u : Fin t → Fin k → ℤ
  /-- the gate function -/
  G : (Fin t → ℤ) → BVec k → Bool
  hu : ∀ l i, |u l i| ≤ w

/-- `g(x,y) = 1`. -/
def MGate.fires {k w t : ℕ} (g : MGate k w t) (x y : BVec k) : Prop :=
  g.G (fun l => ∑ i, g.u l i * ((x i : ℕ) : ℤ)) y = true

/-- A `MOD_m ∘ MGate_{w,t}` circuit of size `s` with accepting set `{0}` or `ℤ_m ∖ {0}` computes
`IP_q` or `¬ IP_q`. -/
def MultiComputesIPq (q m w t k s : ℕ) : Prop :=
  ∃ (a : Fin s → ℤ) (A : Set (ZMod m)) (g : Fin s → MGate k w t),
    (A = {0} ∨ A = {0}ᶜ) ∧
    ((∀ x y : BVec k, modTop m A a (fun j => (g j).fires x y) ↔ IPq q x y) ∨
      (∀ x y : BVec k, modTop m A a (fun j => (g j).fires x y) ↔ ¬ IPq q x y))

/-- **Theorem M for `t` forms per gate.** -/
def M_multi : Prop :=
  ∀ q m w t : ℕ, 2 ≤ q → 2 ≤ m → Nat.Coprime m q → 1 ≤ w → 1 ≤ t →
    ∃ k₁ : ℕ, ∀ k s : ℕ, k₁ ≤ k → MultiComputesIPq q m w t k s →
      Real.exp (epsM ((2 * w + 1) ^ (Dm m * t)) q * k / Dm m) ≤ (s : ℝ) + 1

namespace ThmM

section YoungM

variable {k w t s : ℕ}

/-- The weights of the forms `(j, l)`, `j ∈ S`, at position `i`, shifted into `Fin (2w+1)`. -/
def mwvec (g : Fin s → MGate k w t) (S : Finset (Fin s)) (i : Fin k) :
    S × Fin t → Fin (2 * w + 1) :=
  fun jl => ⟨((g jl.1).u jl.2 i + w).toNat, by
    have h := abs_le.mp ((g jl.1).hu jl.2 i)
    omega⟩

theorem mwvec_val (g : Fin s → MGate k w t) (S : Finset (Fin s)) (i : Fin k) (jl : S × Fin t) :
    (((mwvec g S i jl : ℕ) : ℤ)) - w = (g jl.1).u jl.2 i := by
  have h := abs_le.mp ((g jl.1).hu jl.2 i)
  simp only [mwvec]
  rw [Int.toNat_of_nonneg (by omega)]
  ring

/-- **Lemma 3.10 for `MGate`s.** -/
theorem young_struct_m (g : Fin s → MGate k w t) (S : Finset (Fin s)) (c : ℕ)
    (hc : (2 * w + 1) ^ (S.card * t) ≤ c) :
    ∃ (lab : Fin k → Fin c) (Φ : (Fin c → ℕ) → BVec k → Prop),
      ∀ x y : BVec k, (∀ j ∈ S, (g j).fires x y) ↔ Φ (ct lab (supp x)) y := by
  classical
  have hcard : Fintype.card (S × Fin t → Fin (2 * w + 1)) ≤ Fintype.card (Fin c) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    exact hc
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  let lab : Fin k → Fin c := fun i => emb (mwvec g S i)
  let val : S × Fin t → Fin c → ℤ := fun jl b =>
    if h : ∃ v, emb v = b then ((h.choose jl : ℕ) : ℤ) - w else 0
  have hval : ∀ jl : S × Fin t, ∀ i, val jl (lab i) = (g jl.1).u jl.2 i := by
    intro jl i
    have h : ∃ v, emb v = lab i := ⟨mwvec g S i, rfl⟩
    simp only [val, dif_pos h]
    have hv : h.choose = mwvec g S i := emb.injective h.choose_spec
    rw [hv, mwvec_val]
  have hlin : ∀ (j : S) (l : Fin t) (x : BVec k), (∑ i, (g j).u l i * ((x i : ℕ) : ℤ)) =
      ∑ b, val (j, l) b * ((ct lab (supp x) b : ℕ) : ℤ) := by
    intro j l x
    rw [← sum_by_blocks lab (val (j, l)) (supp x)]
    have : ∀ i, (g j).u l i * ((x i : ℕ) : ℤ) = if i ∈ supp x then val (j, l) (lab i) else 0 := by
      intro i
      rw [hval (j, l) i]
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
      generalize x i = a
      rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with h | h <;> subst h <;> simp
    rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_ite_mem, Finset.univ_inter]
  refine ⟨lab, fun cv y => ∀ j : S,
    (g j).G (fun l => ∑ b, val (j, l) b * ((cv b : ℕ) : ℤ)) y = true, fun x y => ?_⟩
  have hfun : ∀ j : S, (fun l => ∑ i, (g j).u l i * ((x i : ℕ) : ℤ)) =
      fun l => ∑ b, val (j, l) b * ((ct lab (supp x) b : ℕ) : ℤ) := fun j => funext fun l => hlin j l x
  constructor
  · intro h j
    have := h j j.2
    rwa [MGate.fires, hfun j] at this
  · intro h j hj
    have := h ⟨j, hj⟩
    rw [MGate.fires, hfun ⟨j, hj⟩]
    exact this

end YoungM

open scoped Classical in
/-- **Corollary 3.11 for `MGate`s**: the cover for one prime `p ∣ m` is, for each `y`, a Young sum in `x` with
at most `(s+1)^{D}` pieces, each with at most `c = (2w+1)^D` blocks. -/
theorem cover_m {m w t k s : ℕ} (a : Fin s → ℤ) (g : Fin s → MGate k w t) (p : ℕ)
    (hp : p ∈ m.primeFactors) :
    ∃ (𝒥 : Finset (Fin s →₀ ℕ)) (lab : (Fin s →₀ ℕ) → Fin k → Fin ((2 * w + 1) ^ (Dm m * t)))
      (φ : BVec k → (Fin s →₀ ℕ) → (Fin ((2 * w + 1) ^ (Dm m * t)) → ℕ) → ZMod p),
      𝒥.card ≤ (s + 1) ^ Dm m ∧ ∀ x y : BVec k, youngSum 𝒥 lab (φ y) (supp x) =
        if ((p ^ m.factorization p : ℕ) : ℤ) ∣
            ∑ j, a j * (if (g j).fires x y then (1 : ℤ) else 0) then 0 else 1 := by
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  obtain ⟨P, hPd, hml, hcard, hev⟩ := pp_poly (p := p) (m.factorization p) a
  have hD := primePow_le_Dm m p hp
  have hsupp : ∀ μ ∈ P.support, (2 * w + 1) ^ (μ.support.card * t) ≤ (2 * w + 1) ^ (Dm m * t) := by
    intro μ hμ
    refine Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right t ?_)
    calc μ.support.card = ∑ j ∈ μ.support, 1 := by simp
      _ ≤ ∑ j ∈ μ.support, μ j := Finset.sum_le_sum fun j hj =>
          Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
      _ = μ.sum (fun _ e => e) := rfl
      _ ≤ P.totalDegree := le_totalDegree hμ
      _ ≤ _ := hPd.trans hD
  have hY : ∀ μ : Fin s →₀ ℕ, ∃ (lab : Fin k → Fin ((2 * w + 1) ^ (Dm m * t)))
      (Φ : (Fin ((2 * w + 1) ^ (Dm m * t)) → ℕ) → BVec k → Prop),
      μ ∈ P.support → ∀ x y : BVec k,
        (∀ j ∈ μ.support, (g j).fires x y) ↔ Φ (ct lab (supp x)) y := by
    intro μ
    by_cases hμ : μ ∈ P.support
    · obtain ⟨lab, Φ, h⟩ := young_struct_m g μ.support _ (hsupp μ hμ)
      exact ⟨lab, Φ, fun _ => h⟩
    · exact ⟨fun _ => ⟨0, by positivity⟩, fun _ _ => True, fun h => absurd h hμ⟩
  choose lab Φ hΦ using hY
  refine ⟨P.support, lab, fun y μ cv => P.coeff μ * (if Φ μ cv y then 1 else 0), ?_, ?_⟩
  · exact hcard.trans (Nat.pow_le_pow_right (by omega) hD)
  · intro x y
    let z : Fin s → Fin 2 := fun j => if (g j).fires x y then 1 else 0
    have hz := hev z
    rw [show pt01 z = fun j => ((z j : ℕ) : ZMod p) from rfl, eval_multilinear P hml z] at hz
    have hsum : (∑ j, a j * ((z j : ℕ) : ℤ)) =
        ∑ j, a j * (if (g j).fires x y then (1 : ℤ) else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [z]
      split_ifs <;> simp
    rw [hsum] at hz
    rw [← hz]
    unfold youngSum
    refine Finset.sum_congr rfl fun μ hμ => ?_
    show P.coeff μ * (if Φ μ (ct (lab μ) (supp x)) y then 1 else 0) =
      P.coeff μ * (if ∀ i ∈ μ.support, z i = 1 then 1 else 0)
    congr 1
    have hiff : (∀ i ∈ μ.support, z i = 1) ↔ Φ μ (ct (lab μ) (supp x)) y := by
      rw [← hΦ μ hμ x y]
      refine forall₂_congr fun i _ => ?_
      simp only [z]
      split_ifs with h <;> simp [h]
    by_cases h : Φ μ (ct (lab μ) (supp x)) y
    · rw [if_pos h, if_pos (hiff.mpr h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mp h'))]

open scoped Classical in
/-- **Theorem M for gates depending on `t` linear forms**, from the one-sided lemma. -/
theorem M_multi_of_osl (hosl : OSL) : M_multi := by
  intro q m w t hq hm hcop hw ht
  have hD1 := Dm_pos m hm
  have hc3 : 3 ≤ (2 * w + 1) ^ (Dm m * t) :=
    le_trans (by omega) (Nat.le_self_pow (Nat.mul_ne_zero (by omega) (by omega)) (2 * w + 1))
  have hcop' : ∀ p ∈ m.primeFactors, ¬ p ∣ q := fun p hp hpq => by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpq' := Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp) hcop
    exact hpp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hpq' (dvd_refl p) hpq)
  have hk0 : ∀ p ∈ m.primeFactors, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ (ι : Type) (𝒥 : Finset ι) (lab : ι → Fin k → Fin ((2 * w + 1) ^ (Dm m * t)))
        (φ : ι → (Fin ((2 * w + 1) ^ (Dm m * t)) → ℕ) → ZMod p),
        (𝒥.card : ℝ) ≤ Real.exp (epsM ((2 * w + 1) ^ (Dm m * t)) q * k) →
        ∀ (Y : Finset (Fin k)) (r : ℕ),
          (∀ u : Finset (Fin k), (u ∩ Y).card % q = r % q → youngSum 𝒥 lab φ u = 0) →
          ∀ x : Finset (Fin k), Generic 𝒥 lab Y x → youngSum 𝒥 lab φ x = 0 :=
    fun p hp => hosl q p _ (Nat.prime_of_mem_primeFactors hp) hq (hcop' p hp) (by omega)
  choose! k0 hk0 using hk0
  set c : ℕ := (2 * w + 1) ^ (Dm m * t) with hcdef
  set D : ℕ := Dm m with hDdef
  set ε : ℝ := epsM c q with hεdef
  have hrm := primeFactors_card_pos m hm
  set A : ℝ := 6 * (c : ℝ) ^ 2 * m.primeFactors.card * 4 ^ (q - 1) with hAdef
  have hA1 : 1 ≤ A := by
    have h1 : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
    have h2 : (1 : ℝ) ≤ m.primeFactors.card := by exact_mod_cast hrm
    have h3 : (1 : ℝ) ≤ 4 ^ (q - 1) := one_le_pow₀ (by norm_num)
    have h4 : (1 : ℝ) ≤ (c : ℝ) ^ 2 := one_le_pow₀ h1
    rw [hAdef]
    nlinarith [mul_le_mul h4 h2 zero_le_one (by positivity),
      mul_le_mul (mul_le_mul h4 h2 zero_le_one (by positivity)) h3 zero_le_one (by positivity)]
  refine ⟨max (m.primeFactors.sup k0) (max (q - 1) (⌈10 ^ 4 * (c : ℝ) ^ 2 * Real.log A⌉₊ + 1)),
    fun k s hk hcomp => ?_⟩
  rw [max_le_iff, max_le_iff] at hk
  obtain ⟨hkK, hkq, hklog⟩ := hk
  by_contra hlt
  push_neg at hlt
  have hcpos : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hsD : ((s : ℝ) + 1) ^ D < Real.exp (ε * k) := by
    calc ((s : ℝ) + 1) ^ D < (Real.exp (ε * k / D)) ^ D :=
          pow_lt_pow_left₀ hlt (by positivity) (by omega)
      _ = Real.exp (ε * k) := by
          rw [← Real.exp_nat_mul]
          congr 1
          have : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
          field_simp
  obtain ⟨a, A', g, hA', hf⟩ := hcomp
  set L : BVec k → BVec k → ℤ := fun x y => ∑ j, a j * (if (g j).fires x y then (1 : ℤ) else 0)
    with hLdef
  have hmod : ∀ x y, modTop m A' a (fun j => (g j).fires x y) ↔ ((L x y : ℤ) : ZMod m) ∈ A' := by
    intro x y
    unfold modTop
    simp only [hLdef]
    push_cast
    rfl
  have hcast : ∀ x y, ((L x y : ℤ) : ZMod m) = 0 ↔ (m : ℤ) ∣ L x y := fun x y =>
    ZMod.intCast_zmod_eq_zero_iff_dvd _ _
  have h1q : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
  have hcase : ∃ r : ℕ, (∀ x y, ip x y % q = r % q → (m : ℤ) ∣ L x y) ∧
      ((∀ x y, ¬ (m : ℤ) ∣ L x y ↔ ip x y % q = 0) ∨
        (∀ x y, ¬ (m : ℤ) ∣ L x y ↔ ip x y % q ≠ 0)) := by
    rcases hA' with hA0 | hA0 <;> rcases hf with hf | hf
    · -- `A = {0}`, `IP_q`
      have e : ∀ x y, (m : ℤ) ∣ L x y ↔ ip x y % q = 0 := fun x y => by
        rw [← hcast, ← Set.mem_singleton_iff, ← hA0, ← hmod, hf]
        rfl
      refine ⟨0, fun x y h => (e x y).mpr (by simpa using h), Or.inr fun x y => ?_⟩
      rw [e]
    · -- `A = {0}`, `¬IP_q`
      have e : ∀ x y, (m : ℤ) ∣ L x y ↔ ip x y % q ≠ 0 := fun x y => by
        rw [← hcast, ← Set.mem_singleton_iff, ← hA0, ← hmod, hf]
        rfl
      refine ⟨1, fun x y h => (e x y).mpr (by rw [h, h1q]; exact one_ne_zero),
        Or.inl fun x y => ?_⟩
      rw [e, not_not]
    · -- `A = {0}ᶜ`, `IP_q`
      have e : ∀ x y, ¬ (m : ℤ) ∣ L x y ↔ ip x y % q = 0 := fun x y => by
        rw [← hcast, ← Set.mem_singleton_iff, ← Set.mem_compl_iff, ← hA0, ← hmod, hf]
        rfl
      refine ⟨1, fun x y h => ?_, Or.inl e⟩
      by_contra hn
      have := (e x y).mp hn
      rw [h, h1q] at this
      exact one_ne_zero this
    · -- `A = {0}ᶜ`, `¬IP_q`
      have e : ∀ x y, ¬ (m : ℤ) ∣ L x y ↔ ip x y % q ≠ 0 := fun x y => by
        rw [← hcast, ← Set.mem_singleton_iff, ← Set.mem_compl_iff, ← hA0, ← hmod, hf]
        rfl
      refine ⟨0, fun x y h => ?_, Or.inr e⟩
      by_contra hn
      exact (e x y).mp hn (by simpa using h)
  obtain ⟨r, hr, hZ⟩ := hcase
  -- the covers
  haveI : NeZero c := ⟨by omega⟩
  have hcov := fun p (hp : p ∈ m.primeFactors) => cover_m (m := m) a g p hp
  choose! 𝒥 lab φ hcard hval using hcov
  -- each cover is rarely nonzero
  set E : ℝ := Real.exp (-(k / (10 ^ 4 * (c : ℝ) ^ 2))) with hEdef
  have hrare : ∀ p ∈ m.primeFactors,
      ((univ.filter fun xy : BVec k × BVec k =>
        youngSum (𝒥 p) (lab p) (φ p xy.2) (supp xy.1) ≠ 0).card : ℝ) ≤
        6 * (c : ℝ) ^ 2 * E * 4 ^ k := by
    intro p hp
    have hcardR : ((𝒥 p).card : ℝ) ≤ Real.exp (ε * k) :=
      le_trans (by exact_mod_cast hcard p hp) hsD.le
    have h2 := two_sided q p c k (𝒥 p) (lab p) (φ p) r
      (fun Y ψ hY x hx => hk0 p hp k ((Finset.le_sup hp).trans hkK) _ (𝒥 p) (lab p) ψ hcardR Y r
        hY x hx)
      (fun x y hxy => by
        rw [hval p hp x y, if_pos]
        exact (Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd m p)).trans (hr x y hxy))
    have h3 := card_not_generic k c (by omega) (𝒥 p) (lab p)
    have h4 : ((c : ℝ) * (𝒥 p).card) ^ 2 ≤ (c : ℝ) ^ 2 * Real.exp (2 * ε * k) := by
      rw [mul_pow, show 2 * ε * k = ε * k + ε * k by ring, Real.exp_add]
      have h0 : (0 : ℝ) ≤ (𝒥 p).card := Nat.cast_nonneg _
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h5 : Real.exp (2 * ε * k) * Real.exp (-(k / (5000 * (c : ℝ) ^ 2))) ≤ E := by
      rw [← Real.exp_add, hEdef, Real.exp_le_exp]
      have h2e := two_eps_le c q (by omega) (by omega)
      have hk0' : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have : 2 * ε * k ≤ k / (10 ^ 4 * (c : ℝ) ^ 2) := by
        rw [hεdef, div_eq_mul_one_div]
        nlinarith
      have e2 : (k : ℝ) / (5000 * (c : ℝ) ^ 2) = 2 * (k / (10 ^ 4 * (c : ℝ) ^ 2)) := by
        field_simp
        ring
      linarith
    calc ((univ.filter fun xy : BVec k × BVec k =>
          youngSum (𝒥 p) (lab p) (φ p xy.2) (supp xy.1) ≠ 0).card : ℝ)
        ≤ ((univ.filter fun YX : Finset (Fin k) × Finset (Fin k) =>
          ¬ Generic (𝒥 p) (lab p) YX.1 YX.2).card : ℝ) := by exact_mod_cast h2
      _ ≤ 6 * ((c : ℝ) * (𝒥 p).card) ^ 2 * Real.exp (-(k / (5000 * c ^ 2))) * 4 ^ k := h3
      _ ≤ 6 * ((c : ℝ) ^ 2 * Real.exp (2 * ε * k)) * Real.exp (-(k / (5000 * c ^ 2))) * 4 ^ k := by
          gcongr
      _ = 6 * (c : ℝ) ^ 2 * (Real.exp (2 * ε * k) * Real.exp (-(k / (5000 * c ^ 2)))) * 4 ^ k := by
          ring
      _ ≤ 6 * (c : ℝ) ^ 2 * E * 4 ^ k := by gcongr
  -- the set where the top sum is nonzero mod `m` is covered by the supports
  have hcover : (univ.filter fun xy : BVec k × BVec k => ¬ (m : ℤ) ∣ L xy.1 xy.2) ⊆
      m.primeFactors.biUnion fun p => univ.filter fun xy : BVec k × BVec k =>
        youngSum (𝒥 p) (lab p) (φ p xy.2) (supp xy.1) ≠ 0 := by
    intro xy hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy
    rw [int_dvd_iff_primePow m (by omega)] at hxy
    push_neg at hxy
    obtain ⟨p, hp, hnd⟩ := hxy
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨p, hp, ?_⟩
    haveI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    rw [hval p hp, if_neg hnd]
    exact one_ne_zero
  have hupper : ((univ.filter fun xy : BVec k × BVec k => ¬ (m : ℤ) ∣ L xy.1 xy.2).card : ℝ) ≤
      m.primeFactors.card * (6 * (c : ℝ) ^ 2 * E * 4 ^ k) := by
    calc ((univ.filter fun xy : BVec k × BVec k => ¬ (m : ℤ) ∣ L xy.1 xy.2).card : ℝ)
        ≤ ∑ p ∈ m.primeFactors, ((univ.filter fun xy : BVec k × BVec k =>
          youngSum (𝒥 p) (lab p) (φ p xy.2) (supp xy.1) ≠ 0).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ m.primeFactors, 6 * (c : ℝ) ^ 2 * E * 4 ^ k := Finset.sum_le_sum hrare
      _ = m.primeFactors.card * (6 * (c : ℝ) ^ 2 * E * 4 ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  -- the set has constant density
  have hlower : (4 : ℝ) ^ k ≤
      ((univ.filter fun xy : BVec k × BVec k => ¬ (m : ℤ) ∣ L xy.1 xy.2).card : ℝ) * 4 ^ (q - 1) := by
    have h4 : (4 : ℕ) ≤ 4 ^ (q - 1) := by
      calc (4 : ℕ) = 4 ^ 1 := by norm_num
        _ ≤ 4 ^ (q - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rcases hZ with hZ | hZ
    · have heq : (univ.filter fun xy : BVec k × BVec k => ¬ (m : ℤ) ∣ L xy.1 xy.2) =
          univ.filter fun xy : BVec k × BVec k => ip xy.1 xy.2 % q = 0 := by
        ext xy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hZ xy.1 xy.2
      rw [heq, card_ip_filter k q (fun n => n % q = 0)]
      exact_mod_cast density_zero k q hq hkq
    · have heq : (univ.filter fun xy : BVec k × BVec k => ¬ (m : ℤ) ∣ L xy.1 xy.2) =
          univ.filter fun xy : BVec k × BVec k => ip xy.1 xy.2 % q ≠ 0 := by
        ext xy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hZ xy.1 xy.2
      rw [heq, card_ip_filter k q (fun n => n % q ≠ 0)]
      have := density_ne_zero k q hq (by omega)
      have h' := Nat.mul_le_mul_left
        (univ.filter fun XY : Finset (Fin k) × Finset (Fin k) => (XY.1 ∩ XY.2).card % q ≠ 0).card h4
      exact_mod_cast this.trans h'
  -- contradiction with the choice of `k₁`
  have hcomb : (1 : ℝ) ≤ A * E := by
    have h4k : (0 : ℝ) < 4 ^ k := by positivity
    have := hlower.trans (mul_le_mul_of_nonneg_right hupper (by positivity))
    rw [hAdef]
    nlinarith
  have hlogk : 10 ^ 4 * (c : ℝ) ^ 2 * Real.log A < k := by
    have := Nat.le_ceil (10 ^ 4 * (c : ℝ) ^ 2 * Real.log A)
    have hk' : ((⌈10 ^ 4 * (c : ℝ) ^ 2 * Real.log A⌉₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hklog
    push_cast at hk'
    linarith
  have hAE : A * E < 1 := by
    rw [hEdef, ← Real.exp_log (by linarith : (0 : ℝ) < A), ← Real.exp_add]
    have hpos : (0 : ℝ) < 10 ^ 4 * (c : ℝ) ^ 2 := by positivity
    have : Real.log A < k / (10 ^ 4 * (c : ℝ) ^ 2) := by
      rw [lt_div_iff₀ hpos]
      linarith
    calc Real.exp (Real.log A + -(k / (10 ^ 4 * (c : ℝ) ^ 2))) < Real.exp 0 :=
          Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  linarith


/-- **Theorem M for `t` forms per gate**, unconditionally. -/
theorem M_multi_holds : M_multi := M_multi_of_osl osl_holds

end ThmM

end EpRigidity
