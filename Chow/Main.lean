/-
Lower bound: every regular determinantal representation of `F_{r,5}` over an infinite
field with `2 ≠ 0` has size at least `4 r + 1`.
-/
import PermN.SchurHom
import PermN.Symm
import PermN.SymmSchur
import PermN.Codim
import PermN.NoVanish
import Chow.Basic
import Chow.NoVanish

open Matrix Finset Module Polynomial PermN

namespace Chow

variable {F : Type*} [Field F] {r : ℕ}

theorem finrank_V : finrank F (Fin r → Fin 5 → F) = 5 * r := by
  simp [Module.finrank_pi_fintype, mul_comm]

/-- The coefficient of `lam` in `chow5 (v + lam • e)` for a unit vector `e`. -/
theorem lineP_single_coeff_one (v : Fin r → Fin 5 → F) (i : Fin r) (j₀ : Fin 5) :
    (lineP v (Pi.single i (Pi.single j₀ 1))).coeff 1 = ∏ j ∈ univ.erase j₀, v i j := by
  classical
  rw [lineP, finsetSum_coeff, Finset.sum_eq_single i]
  · rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ j₀)]
    have h1 : ∏ j ∈ univ.erase j₀,
        (C (v i j) + X * C ((Pi.single i (Pi.single j₀ 1) : Fin r → Fin 5 → F) i j))
          = C (∏ j ∈ univ.erase j₀, v i j) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun j hj => ?_
      have : j ≠ j₀ := Finset.ne_of_mem_erase hj
      simp [this]
    rw [h1]
    simp only [Pi.single_eq_same, C_1, mul_one, add_mul, coeff_add, coeff_X_mul,
      ← C_mul, coeff_C]
    simp
  · intro i' _ hi'
    have : ∏ j, (C (v i' j) + X * C ((Pi.single i (Pi.single j₀ 1) : Fin r → Fin 5 → F) i' j))
        = C (∏ j, v i' j) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [Pi.single_eq_of_ne hi']
    rw [this, coeff_C]
    simp
  · simp

/-- The coordinate `(i, j)` as a linear form. -/
def coordL (i : Fin r) (j : Fin 5) : (Fin r → Fin 5 → F) →ₗ[F] F where
  toFun v := v i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Classical in
/-- The dimension bound `N` of the Schur data of `F_{r,5}` is at least `4 r`. -/
theorem card_ge_B [Infinite F] (h2 : (2 : F) ≠ 0)
    (S : SchurDataV (chow5 : (Fin r → Fin 5 → F) → F) 5 ι) {N : ℕ}
    (hN : Budget5 S.b S.c S.D N) : 4 * r ≤ N := by
  obtain ⟨b, c, D, hlow, htop'⟩ := S
  replace hN : Budget5 b c D N := hN
  have hQ0 : ∀ y, b y ⬝ᵥ c y = 0 := fun y => by simpa using hlow 0 (by norm_num) y
  have hQ1 : ∀ y, tri (b y) (D y) (c y) = 0 := fun y => by
    simpa [tri] using hlow 1 (by norm_num) y
  have hQ2 : ∀ y, tri (b y) (D y ^ 2) (c y) = 0 := fun y => hlow 2 (by norm_num) y
  have htop : ∀ y, tri (b y) (D y ^ 3) (c y) = chow5 y := fun y => htop' y
  set K : Submodule F (Fin r → Fin 5 → F) := LinearMap.ker b ⊓ LinearMap.ker c with hK
  have hKb : ∀ z ∈ K, b z = 0 := fun z hz => LinearMap.mem_ker.mp hz.1
  have hKc : ∀ z ∈ K, c z = 0 := fun z hz => LinearMap.mem_ker.mp hz.2
  -- coefficients of the line polynomial through a point of `K`
  have hcoef : ∀ z ∈ K, ∀ y, (lineP z y).coeff 1 = 0
      ∧ (lineP z y).coeff 2 = tri (b y) (D z ^ 3) (c y)
      ∧ (lineP z y).coeff 3
        = tri (b y) (D z ^ 2 * D y + D z * D y * D z + D y * D z ^ 2) (c y) := by
    intro z hz y
    apply poly_coeffs
    intro lam
    rw [lineP_eval, ← htop, cubic_expand b c D (hKb z hz) (hKc z hz)]
  -- the coordinates that vanish on `K`
  set Z : Fin r → Finset (Fin 5) := fun i => univ.filter fun j => ∀ v ∈ K, v i j = 0 with hZdef
  have hZ : ∀ v ∈ K, ∀ i, ∀ j ∈ Z i, v i j = 0 := fun v hv i j hj =>
    (Finset.mem_filter.mp hj).2 v hv
  have hnZ : ∀ i j, j ∉ Z i → ∃ v ∈ K, v i j ≠ 0 := by
    intro i j hj
    by_contra hne
    push Not at hne
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  -- at least two coordinates vanish in every block
  have hZ2 : ∀ i, 2 ≤ (Z i).card := by
    intro i
    by_contra hlt
    obtain ⟨j₀, hj₀⟩ := Finset.card_le_one_iff_subset_singleton.mp (by omega : (Z i).card ≤ 1)
    obtain ⟨v, hvK, hv⟩ := exists_avoid K (univ.erase j₀)
      (fun j => coordL i j)
      (fun j hj => by
        have hjn : j ∉ Z i := fun hmem =>
          Finset.ne_of_mem_erase hj (Finset.mem_singleton.mp (hj₀ hmem))
        obtain ⟨v, hv, hne⟩ := hnZ i j hjn
        exact ⟨v, hv, hne⟩)
    have h1 := (hcoef v hvK (Pi.single i (Pi.single j₀ 1))).1
    rw [lineP_single_coeff_one] at h1
    exact (Finset.prod_ne_zero_iff.mpr fun j hj => hv j hj) h1
  -- dimension of `K`
  have hdimK : finrank F K + ∑ i, (Z i).card ≤ 5 * r := by
    let Lr : K →ₗ[F] ({q : Fin r × Fin 5 // q.2 ∉ Z q.1} → F) :=
      { toFun := fun v q => (v : Fin r → Fin 5 → F) q.1.1 q.1.2
        map_add' := fun v w => by funext q; simp
        map_smul' := fun s v => by funext q; simp }
    have hinj : Function.Injective Lr := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      apply Subtype.ext
      funext i j
      by_cases hj : j ∈ Z i
      · exact hZ v v.2 i j hj
      · exact congrFun hv ⟨(i, j), hj⟩
    have h1 := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype] at h1
    have h3 := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Fin r × Fin 5))) (fun q => q.2 ∈ Z q.1)
    have h4 := card_filter_prod (fun q : Fin r × Fin 5 => q.2 ∈ Z q.1)
    have h5 : ∀ i, (univ.filter fun j : Fin 5 => j ∈ Z i) = Z i := fun i => by ext j; simp
    simp only [h5] at h4
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h3
    omega
  -- a point of `K` that is nonzero at all other coordinates
  obtain ⟨p, hpK, hp⟩ := exists_avoid K (univ.filter fun q : Fin r × Fin 5 => q.2 ∉ Z q.1)
    (fun q => coordL q.1 q.2)
    (fun q hq => hnZ q.1 q.2 (Finset.mem_filter.mp hq).2)
  have hpne : ∀ i j, j ∉ Z i → p i j ≠ 0 := fun i j hj =>
    hp (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  have hbp := hKb p hpK
  have hcp := hKc p hpK
  set π : Fin r → F := fun i => ∏ j ∈ (Z i)ᶜ, p i j with hπ
  have hπne : ∀ i, π i ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.mpr fun j hj => hpne i j (Finset.mem_compl.mp hj)
  -- the Hessian and the term of degree `3` at `p`
  have hblock : ∀ (y : Fin r → Fin 5 → F) (i : Fin r) (n : ℕ),
      (∏ j, (C (p i j) + X * C (y i j))).coeff n
        = if (Z i).card ≤ n then (∏ j ∈ Z i, y i j)
          * (∏ j ∈ (Z i)ᶜ, (C (p i j) + X * C (y i j))).coeff (n - (Z i).card) else 0 :=
    fun y i n => block_coeff (Z i) (p i) (y i) (fun j hj => hZ p hpK i j hj) n
  have hq : ∀ y, tri (b y) (D p ^ 3) (c y)
      = ∑ i, if (Z i).card = 2 then π i * ∏ j ∈ Z i, y i j else 0 := by
    intro y
    rw [← (hcoef p hpK y).2.1, lineP, finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hblock]
    have := hZ2 i
    by_cases h : (Z i).card = 2
    · rw [if_pos (by omega), if_pos h, h, Nat.sub_self, block_coeff_zero, mul_comm]
    · rw [if_neg (by omega), if_neg h]
  have hc3 : ∀ y, (∀ i, (Z i).card = 2 → ∏ j ∈ Z i, y i j = 0) →
      tri (b y) (D p ^ 2 * D y + D p * D y * D p + D y * D p ^ 2) (c y)
        = ∑ i, if (Z i).card = 3 then π i * ∏ j ∈ Z i, y i j else 0 := by
    intro y hy
    rw [← (hcoef p hpK y).2.2, lineP, finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hblock]
    have := hZ2 i
    by_cases h : (Z i).card = 3
    · rw [if_pos (by omega), if_pos h, h, Nat.sub_self, block_coeff_zero, mul_comm]
    · rw [if_neg h]
      by_cases h' : (Z i).card = 2
      · rw [if_pos (by omega), hy i h', zero_mul]
      · rw [if_neg (by omega)]
  -- the subspace from the Krylov argument
  obtain ⟨q, L, hrank, hker⟩ := exists_codim_map_B b c D hN.id
  have hr : finrank F (LinearMap.range (L p)) + 5 * r ≤ N + finrank F K := by
    have := hrank p hbp hcp
    rwa [finrank_V] at this
  set N₁ : Submodule F (Fin r → Fin 5 → F) := LinearMap.ker (L p) with hN₁
  have hrn : finrank F (LinearMap.range (L p)) + finrank F N₁ = 5 * r := by
    rw [← finrank_V (F := F) (r := r)]
    exact LinearMap.finrank_range_add_finrank_ker (L p)
  -- vectors of `N₁` vanish at the blocks with two zero coordinates
  have hpair : ∀ y ∈ N₁, ∀ i (u w : Fin 5), u ≠ w → Z i = {u, w} → y i w = 0 := by
    intro y hy i u w huw hZi
    obtain ⟨x, hbx, hcx⟩ := hker p y (LinearMap.mem_ker.mp hy)
    set e : Fin r → Fin 5 → F := Pi.single i (Pi.single u 1) with he
    have hpol : tri (b y) (D p ^ 3) (c e) + tri (b e) (D p ^ 3) (c y) = 0 := by
      have := pol2 b c D hQ2 hbp hcp h2 x e
      rw [hbx, hcx, tri_vecMul_left, tri_mulVec_right, ← pow_succ', ← pow_succ] at this
      exact this
    have hsum : tri (b (y + e)) (D p ^ 3) (c (y + e)) - tri (b y) (D p ^ 3) (c y)
        - tri (b e) (D p ^ 3) (c e) = 0 := by
      simp only [map_add, tri_add_left, tri_add_right]
      linear_combination hpol
    rw [hq, hq, hq, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single i] at hsum
    · have hcard : (Z i).card = 2 := by rw [hZi]; exact Finset.card_pair huw
      rw [if_pos hcard, if_pos hcard, if_pos hcard, hZi, Finset.prod_pair huw,
        Finset.prod_pair huw, Finset.prod_pair huw] at hsum
      simp only [he, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne huw.symm] at hsum
      have : π i * y i w = 0 := by linear_combination hsum
      exact (mul_eq_zero.mp this).resolve_left (hπne i)
    · intro i' _ hi'
      have he0 : ∀ j, e i' j = 0 := fun j => by simp [he, Pi.single_eq_of_ne hi']
      by_cases h : (Z i').card = 2
      · obtain ⟨j, hj⟩ : (Z i').Nonempty := Finset.card_pos.mp (by omega)
        have hz : ∏ _j ∈ Z i', (0 : F) = 0 := Finset.prod_eq_zero hj rfl
        simp only [if_pos h, Pi.add_apply, he0, add_zero, hz, mul_zero, sub_self]
      · simp only [if_neg h, sub_self]
    · simp
  have hvan : ∀ y ∈ N₁, ∀ i, (Z i).card = 2 → ∀ j ∈ Z i, y i j = 0 := by
    intro y hy i hcard j hj
    obtain ⟨u, w, huw, hZi⟩ := Finset.card_eq_two.mp hcard
    rw [hZi, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact hpair y hy i w j huw.symm (by rw [hZi, Finset.pair_comm])
    · exact hpair y hy i u j huw hZi
  -- the term of degree `3` vanishes on `N₁`
  have hcub : ∀ y ∈ N₁, ∑ i, (if (Z i).card = 3 then π i * ∏ j ∈ Z i, y i j else 0) = 0 := by
    intro y hy
    obtain ⟨x, hbx, hcx⟩ := hker p y (LinearMap.mem_ker.mp hy)
    rw [← hc3 y (fun i hi => by
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (Z i).card)
      exact Finset.prod_eq_zero hj (hvan y hy i hi j hj))]
    exact pointwise_cubic_5 b c D hQ1 hQ2 h2 hbp hcp hbx hcx
  -- restriction to the coordinates in blocks with at most three zero coordinates
  let Sub := {q : Fin r × Fin 5 // (Z q.1).card ≤ 3 ∧ q.2 ∈ Z q.1}
  let ε : (Sub → F) →ₗ[F] (Fin r → Fin 5 → F) :=
    { toFun := fun a i j => if h : (Z i).card ≤ 3 ∧ j ∈ Z i then a ⟨(i, j), h⟩ else 0
      map_add' := fun a a' => by
        funext i j
        by_cases h : (Z i).card ≤ 3 ∧ j ∈ Z i <;> simp [h]
      map_smul' := fun s a => by
        funext i j
        by_cases h : (Z i).card ≤ 3 ∧ j ∈ Z i <;> simp [h] }
  have hε : ∀ (a : Sub → F) i j, ε a i j
      = if h : (Z i).card ≤ 3 ∧ j ∈ Z i then a ⟨(i, j), h⟩ else 0 := fun _ _ _ => rfl
  set N' : Submodule F (Sub → F) := N₁.comap ε with hN'
  have hA : finrank F (Sub → F) ≤ finrank F (LinearMap.range (L p)) + finrank F N' :=
    finrank_comap_ge ε N₁ (finrank F (LinearMap.range (L p))) (by rw [finrank_V]; omega)
  have hcardSub : finrank F (Sub → F) = ∑ i, if (Z i).card ≤ 3 then (Z i).card else 0 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype,
      card_filter_prod (fun q : Fin r × Fin 5 => (Z q.1).card ≤ 3 ∧ q.2 ∈ Z q.1)]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : (Z i).card ≤ 3
    · rw [if_pos h]
      congr 1
      ext j
      simp [h]
    · rw [if_neg h]
      simp [h]
  rw [hcardSub] at hA
  -- the three zero coordinates of a block, in order
  let en : Fin r → Fin 3 → Fin 5 := fun i =>
    if h : (Z i).card = 3 then (Z i).orderEmbOfFin h else fun k => Fin.castLE (by norm_num) k
  have hen : ∀ i (h : (Z i).card = 3), en i = (Z i).orderEmbOfFin h := fun i h => by
    simp only [en, dif_pos h]
  let G : (Sub → F) →ₗ[F] (Fin r → Fin 3 → F) :=
    { toFun := fun a i k => ε a i (en i k)
      map_add' := fun a a' => by funext i k; simp
      map_smul' := fun s a => by funext i k; simp }
  have hG : ∀ a i k, G a i k = ε a i (en i k) := fun _ _ _ => rfl
  set lam : Fin r → F := fun i => if (Z i).card = 3 then π i else 0 with hlam
  have hlam0 : ∀ i, lam i = 0 ↔ (Z i).card ≠ 3 := by
    intro i
    by_cases h : (Z i).card = 3 <;> simp [hlam, h, hπne i]
  have hεvan : ∀ a ∈ N', ∀ i, (Z i).card ≠ 3 → ∀ j, ε a i j = 0 := by
    intro a ha i hi j
    by_cases h : (Z i).card ≤ 3 ∧ j ∈ Z i
    · exact hvan (ε a) ha i (by have := hZ2 i; omega) j h.2
    · rw [hε, dif_neg h]
  let g : N' →ₗ[F] (Fin r → Fin 3 → F) := G.domRestrict N'
  have hginj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    apply Subtype.ext
    funext ⟨⟨i, j⟩, hij⟩
    have h1 : (a : Sub → F) ⟨(i, j), hij⟩ = ε a i j := by rw [hε, dif_pos hij]
    show (a : Sub → F) ⟨(i, j), hij⟩ = 0
    rw [h1]
    by_cases h3 : (Z i).card = 3
    · have hj : j ∈ Set.range ((Z i).orderEmbOfFin h3) := by
        rw [Finset.range_orderEmbOfFin]; exact hij.2
      obtain ⟨k, hk⟩ := hj
      have := congrFun (congrFun ha i) k
      rw [← hk, ← hen i h3]
      exact this
    · exact hεvan a a.2 i h3 j
  have hfin : finrank F N' = finrank F (LinearMap.range g) :=
    (LinearMap.finrank_range_of_inj hginj).symm
  have hN : finrank F (LinearMap.range g) ≤ ∑ i : Fin r, (if lam i = 0 then 0 else 2) :=
    finrank_le_of_cubic_zero lam (LinearMap.range g)
    (by
      rintro _ ⟨a, rfl⟩ i hi k
      exact hεvan a a.2 i ((hlam0 i).mp hi) _)
    (by
      rintro _ ⟨a, rfl⟩
      rw [← hcub (ε a) a.2]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h3 : (Z i).card = 3
      · have hprod : ∏ j ∈ Z i, ε a i j = ∏ k : Fin 3, ε a i ((Z i).orderEmbOfFin h3 k) := by
          conv_lhs => rw [← Finset.map_orderEmbOfFin_univ (Z i) h3]
          rw [Finset.prod_map]
          rfl
        rw [if_pos h3, hprod, Fin.prod_univ_three]
        show lam i * ε a i (en i 0) * ε a i (en i 1) * ε a i (en i 2) = _
        rw [hen i h3]
        simp only [hlam, if_pos h3]
        ring
      · rw [if_neg h3]
        show lam i * ε a i (en i 0) * ε a i (en i 1) * ε a i (en i 2) = _
        rw [(hlam0 i).mpr h3]
        ring)
  -- counting
  have hpt : ∑ i : Fin r, (4 + if lam i = 0 then 0 else 2)
      ≤ ∑ i : Fin r, ((Z i).card + if (Z i).card ≤ 3 then (Z i).card else 0) := by
    apply Finset.sum_le_sum
    intro i _
    have := hZ2 i
    by_cases h3 : (Z i).card = 3
    · rw [if_neg (fun h => (hlam0 i).mp h h3), if_pos (by omega)]
      omega
    · rw [if_pos ((hlam0 i).mpr h3)]
      split_ifs <;> omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hpt
  omega

/-- The polarized identities at a point of the endpoint kernel. -/
theorem hpolK (h2 : (2 : F) ≠ 0) (S : SchurDataV (chow5 : (Fin r → Fin 5 → F) → F) 5 ι)
    (z : Fin r → Fin 5 → F) (hbz : S.b z = 0) (hcz : S.c z = 0) :
    ∀ k, k ≤ 2 → ∀ y y' : Fin r → Fin 5 → F,
      tri (S.b y) (S.D z ^ k) (S.c y') + tri (S.b y') (S.D z ^ k) (S.c y) = 0 := by
  have hQ0 : ∀ y, S.b y ⬝ᵥ S.c y = 0 := fun y => by simpa using S.hlow 0 (by norm_num) y
  have hQ1 : ∀ y, tri (S.b y) (S.D y) (S.c y) = 0 := fun y => by
    simpa [tri] using S.hlow 1 (by norm_num) y
  have hQ2 : ∀ y, tri (S.b y) (S.D y ^ 2) (S.c y) = 0 := fun y => S.hlow 2 (by norm_num) y
  intro k hk y y'
  interval_cases k
  · have := pol0 S.b S.c hQ0 y y'
    simpa [tri] using this
  · have := pol1 S.b S.c S.D hQ1 hbz hcz y y'
    simpa using this
  · exact pol2 S.b S.c S.D hQ2 hbz hcz h2 y y'

/-- The size of the Schur data of `F_{r,5}` is at least `4 r`. -/
theorem card_ge [Infinite F] (h2 : (2 : F) ≠ 0)
    (S : SchurDataV (chow5 : (Fin r → Fin 5 → F) → F) 5 ι) : 4 * r ≤ Fintype.card ι :=
  card_ge_B h2 S (budget5_ord S.b S.c S.D (hpolK h2 S))

/-- **Lower bound.** Every regular determinantal representation of `F_{r,5}` over an
infinite field with `2 ≠ 0` has size at least `4 r + 1`. -/
theorem rdc_chow5_ge [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : (Fin r → Fin 5 → F) →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hdet : ∀ X, (A₀ + A₁ X).det = chow5 X) (hreg : A₀.rank + 1 = m) : 4 * r + 1 ≤ m := by
  obtain ⟨ι, _, _, hcard, ⟨S⟩⟩ :=
    schur_normal_form_hom (V := Fin r → Fin 5 → F) (d := 5) (by norm_num)
      (chow5 : (Fin r → Fin 5 → F) → F) chow5_smul A₀ A₁ hdet hreg
  have := card_ge h2 S
  omega

/-- **Symmetric representations.** A regular determinantal representation of `F_{r,5}` by
symmetric matrices has size at least `8 r + 1`. -/
theorem rsdc_chow5_ge [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : (Fin r → Fin 5 → F) →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ X, (A₁ X)ᵀ = A₁ X)
    (hdet : ∀ X, (A₀ + A₁ X).det = chow5 X) (hreg : A₀.rank + 1 = m) : 8 * r + 1 ≤ m := by
  obtain ⟨ι, _, _, hcard, S, M, hM, hinj, hcM, hDM⟩ :=
    symm_schur_normal_form (V := Fin r → Fin 5 → F) (d := 5) h2 (by norm_num)
      (chow5 : (Fin r → Fin 5 → F) → F) chow5_smul A₀ A₁ hsym₀ hsym₁ hdet hreg
  have := card_ge_B h2 S (budget5_sym S.b S.c S.D M hcM hDM h2 hM hinj (hpolK h2 S))
  omega

end Chow
