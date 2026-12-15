/-
The hafnian of order 14 (degree 7): the dimension bound `N` of its Schur data is at least
`48`, given the Erdős–Gallai bounds for graphs on 14 vertices.
-/
import PermN.Symm
import PermN.SymmSchur
import PermN.ABP
import Hafnian.Coef

open Matrix Finset Module Polynomial PermN

noncomputable section

namespace Hafnian

variable {F : Type*} [Field F]

/-- `S` contains `t` pairwise disjoint edges. -/
def HasMatching {m : ℕ} (S : Finset (Edge m)) (t : ℕ) : Prop :=
  ∃ M : Finset (Edge m), M ⊆ S ∧ M.card = t ∧ IsMatching M

/-- A vertex set with `k` elements is the image of an order embedding of `Fin k`. -/
theorem exists_emb {m k : ℕ} (R : Finset (Fin m)) (h : R.card = k) :
    ∃ r : Fin k ↪o Fin m, univ.map r.toEmbedding = R :=
  ⟨R.orderEmbOfFin h, Finset.map_orderEmbOfFin_univ R h⟩

section torus

variable {m : ℕ}

theorem τ_eq (t : F) (z : Edge m → F) :
    Gen.τ wS t z = fun e => t ^ wE (fun v => 2 ^ v.val) e * z e := rfl

theorem τ_E (t : F) (e : Edge m) :
    Gen.τ wS t (Gen.E e : Edge m → F) = t ^ wS e • (Gen.E e : Edge m → F) := by
  funext q
  by_cases h : q = e
  · subst h; simp [Gen.τ_apply, Gen.E_apply]
  · simp [Gen.τ_apply, Gen.E_apply, h]

/-- The total weight of a vertex set. -/
def WR (R : Finset (Fin m)) : ℕ := ∑ v ∈ R, 2 ^ v.val

theorem hafOn_hom (R : Finset (Fin m)) :
    Gen.Hom wS 0 (WR R) (hafOn R : (Edge m → F) → F) := by
  intro t z
  rw [pow_zero, one_mul, τ_eq]
  exact hafOn_torus R _ t z

theorem coefH_bihom (k : ℕ) (R : Finset (Fin m)) (t : F) (z y : Edge m → F) :
    coefH k R (Gen.τ wS t z) (Gen.τ wS t y) = t ^ WR R * coefH k R z y := by
  rw [τ_eq, τ_eq]
  exact coefH_torus k R _ t z y

theorem grad_hom (e : Edge m) :
    Gen.Hom wS (wS e) (WR (univ : Finset (Fin m))) (fun z : Edge m → F => coefH 1 univ z (Gen.E e)) := by
  intro t z
  show t ^ wS e * coefH 1 univ (Gen.τ wS t z) (Gen.E e) = t ^ WR (univ : Finset (Fin m)) * coefH 1 univ z (Gen.E e)
  rw [← coefH_bihom 1 univ t z (Gen.E e), τ_E, coefH_smul_right, pow_one]

theorem hess_hom (e f : Edge m) :
    Gen.Hom wS (wS e + wS f) (WR (univ : Finset (Fin m)))
      (fun z : Edge m → F => coefH 2 univ z ((Gen.E e : Edge m → F) + Gen.E f)) := by
  intro t z
  show t ^ (wS e + wS f) * coefH 2 univ (Gen.τ wS t z) ((Gen.E e : Edge m → F) + Gen.E f)
    = t ^ WR (univ : Finset (Fin m)) * coefH 2 univ z ((Gen.E e : Edge m → F) + Gen.E f)
  rw [← coefH_bihom 2 univ t z ((Gen.E e : Edge m → F) + Gen.E f)]
  have : Gen.τ wS t ((Gen.E e : Edge m → F) + Gen.E f)
      = t ^ wS e • (Gen.E e : Edge m → F) + t ^ wS f • (Gen.E f : Edge m → F) := by
    rw [← τ_E, ← τ_E]
    funext q
    simp [Gen.τ_apply, mul_add]
  rw [this, coefH_two_scaled, pow_add]

end torus

/-! ### Small perfect matchings -/

instance {m : ℕ} (R : Finset (Fin m)) (A : Finset (Edge m)) : Decidable (IsPM R A) := by
  unfold IsPM
  simp only [ExistsUnique]
  infer_instance

/-- The six edges on four vertices; the edge `p4 i.rev` is the complement of `p4 i`. -/
def p4 : Fin 6 → Edge 4 :=
  ![⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩, ⟨(1, 2), by decide⟩,
    ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩]

theorem p4_pm : ∀ i j : Fin 6,
    (p4 i ≠ p4 j.rev ∧ IsPM univ {p4 i, p4 j.rev}) ↔ i = j := by
  decide

/-- Three pairwise disjoint perfect matchings on six vertices. -/
def B6 : Fin 3 → Finset (Edge 6) :=
  ![{⟨(0, 1), by decide⟩, ⟨(2, 3), by decide⟩, ⟨(4, 5), by decide⟩},
    {⟨(0, 2), by decide⟩, ⟨(1, 4), by decide⟩, ⟨(3, 5), by decide⟩},
    {⟨(0, 3), by decide⟩, ⟨(1, 5), by decide⟩, ⟨(2, 4), by decide⟩}]

theorem B6_pm : ∀ i : Fin 3, IsPM univ (B6 i) := by
  decide

theorem B6_card : ∀ i : Fin 3, (B6 i).card = 3 := by decide

theorem B6_disjoint : ∀ i j : Fin 3, i ≠ j → Disjoint (B6 i) (B6 j) := by decide

/-! ### The Schur data of the hafnian of order 14 -/

theorem card_edge14 : Fintype.card (Edge 14) = 91 := by decide

theorem finrank_V7 : finrank F (Edge 14 → F) = 91 := by
  rw [Module.finrank_fintype_fun_eq_card, card_edge14]

section Schur

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  (S : SchurDataV (haf 7 : (Edge 14 → F) → F) 7 ι)

theorem hlow4 : ∀ k, k ≤ 4 → ∀ y, tri (S.b y) (S.D y ^ k) (S.c y) = 0 := fun k hk y =>
  S.hlow k (by omega) y

theorem htop5 : ∀ y, tri (S.b y) (S.D y ^ 5) (S.c y) = haf 7 y := fun y => S.htop y

/-- The endpoint kernel `K = ker b ∩ ker c`. -/
def K : Submodule F (Edge 14 → F) := LinearMap.ker S.b ⊓ LinearMap.ker S.c

theorem hb {z : Edge 14 → F} (hz : z ∈ K S) : S.b z = 0 := LinearMap.mem_ker.mp hz.1
theorem hc {z : Edge 14 → F} (hz : z ∈ K S) : S.c z = 0 := LinearMap.mem_ker.mp hz.2

variable [Infinite F]

theorem hpol {z : Edge 14 → F} (hz : z ∈ K S) : ∀ k, k ≤ 4 → ∀ y y' : Edge 14 → F,
    tri (S.b y) (S.D z ^ k) (S.c y') + tri (S.b y') (S.D z ^ k) (S.c y) = 0 := fun k hk y y' =>
  pol_gen S.b S.c S.D (hb S hz) (hc S hz) (hlow4 S) k hk y y'

/-- The coefficients of `lam`, `lam ^ 2`, `lam ^ 3` of `haf (z + lam • y)` for `z ∈ K`. -/
theorem coefs {z : Edge 14 → F} (hz : z ∈ K S) (y : Edge 14 → F) :
    coefH 1 univ z y = 0 ∧ coefH 2 univ z y = tri (S.b y) (S.D z ^ 5) (S.c y)
      ∧ coefH 3 univ z y = tri (S.b y) (S1 (S.D z) (S.D y) 5) (S.c y) := by
  obtain ⟨Rp, hR⟩ := line_expand S.b S.c S.D (hb S hz) (hc S hz) 5 y
  have := poly_coeffs3 (lineH univ z y) _ _ Rp (fun lam => by
    rw [lineH_eval, ← hR lam, htop5]
    rfl)
  rwa [lineH_coeff, lineH_coeff, lineH_coeff] at this

theorem hess_unit {z : Edge 14 → F} (hz : z ∈ K S) (e f : Edge 14) :
    tri (S.b (Gen.E e)) (S.D z ^ 5) (S.c (Gen.E f))
      + tri (S.b (Gen.E f)) (S.D z ^ 5) (S.c (Gen.E e))
      = coefH 2 univ z ((Gen.E e : Edge 14 → F) + Gen.E f) := by
  have h0 : ∀ g : Edge 14, coefH 2 univ z (Gen.E g : Edge 14 → F) = 0 := by
    intro g
    have := coefH_two_scaled univ z g g (1 : F) 0
    simpa using this
  have h1 := (coefs S hz ((Gen.E e : Edge 14 → F) + Gen.E f)).2.1
  have h2 := (coefs S hz (Gen.E e : Edge 14 → F)).2.1
  have h3 := (coefs S hz (Gen.E f : Edge 14 → F)).2.1
  rw [h0] at h2 h3
  rw [h1]
  simp only [map_add, tri_add_left, tri_add_right]
  linear_combination h2 + h3

/-- The pivots of `K` contain no matching of size `6`. -/
theorem no6 : ¬ HasMatching (Gen.pivots wS (K S)) 6 := by
  rintro ⟨M, hMS, hcard, hM⟩
  have hfree : (free M).card = 2 := by
    have := hM.card_free
    omega
  obtain ⟨r, hr⟩ := exists_emb (free M) hfree
  let e₀ : Edge 14 := edgeEmb r ⟨(0, 1), by decide⟩
  have hPM : IsPM (free M) {e₀} := by
    have h1 : IsPM (univ : Finset (Fin 2)) {⟨(0, 1), by decide⟩} := by
      unfold IsPM
      simp only [ExistsUnique]
      decide
    have h2 := (isPM_map_iff r {⟨(0, 1), by decide⟩}).mpr h1
    rwa [hr, Finset.map_singleton] at h2
  have h := Gen.torus wS wS_injective (K S) (coefH_mem 1 univ (Gen.E e₀)) (grad_hom e₀)
    (fun z hz => (coefs S hz _).1) (ind M)
  rw [sum_ind hMS, coefH_matching 1 M hM (by omega), E_eq_ind, hafOn_ind _ _ (by simp [hfree]),
    if_pos hPM] at h
  exact one_ne_zero h

set_option maxRecDepth 8000 in
/-- A matching of size `5` among the pivots gives a Hessian minor of size `6`. -/
theorem rank5 {N : ℕ} (hN : Budget7 S.b S.c S.D N)
    (h : HasMatching (Gen.pivots wS (K S)) 5) : 91 + 12 ≤ N + finrank F (K S) := by
  obtain ⟨M, hMS, hcard, hM⟩ := h
  have hfree : (free M).card = 4 := by
    have := hM.card_free
    omega
  obtain ⟨r, hr⟩ := exists_emb (free M) hfree
  let ed : Fin 6 → Edge 14 := fun i => edgeEmb r (p4 i)
  let fd : Fin 6 → Edge 14 := fun j => edgeEmb r (p4 j.rev)
  let Gm : (Edge 14 → F) → Matrix (Fin 6) (Fin 6) F := fun z =>
    Matrix.of fun i j => coefH 2 univ z ((Gen.E (ed i) : Edge 14 → F) + Gen.E (fd j))
  have hG : ∀ z i j, Gm z i j
      = coefH 2 univ z ((Gen.E (ed i) : Edge 14 → F) + Gen.E (fd j)) := fun _ _ _ => rfl
  -- the minor at the indicator of `M` is the identity matrix
  have hval : Gm (ind M) = 1 := by
    ext i j
    rw [hG, coefH_matching 2 M hM (by omega)]
    by_cases hne : ed i = fd j
    · have hp : p4 i = p4 j.rev := (edgeEmb r).injective hne
      have hij : i ≠ j := fun e => ((p4_pm i j).mpr e).1 hp
      rw [Matrix.one_apply_ne hij, hne]
      have h2e : (Gen.E (fd j) : Edge 14 → F) + Gen.E (fd j) = (2 : F) • ind {fd j} := by
        rw [E_eq_ind, two_smul]
      rw [h2e, hafOn_smul, hafOn_ind _ _ (by rw [Finset.card_singleton, hfree]; norm_num),
        if_neg, mul_zero]
      intro hPM
      have := hPM.card
      rw [Finset.card_singleton, hfree] at this
      omega
    · rw [E_add_E hne, hafOn_ind _ _ (by rw [Finset.card_pair hne, hfree])]
      have hmap : ({ed i, fd j} : Finset (Edge 14)) = ({p4 i, p4 j.rev} : Finset (Edge 4)).map
          (edgeEmb r) := by
        rw [Finset.map_insert, Finset.map_singleton]
      have hiff : IsPM (free M) {ed i, fd j} ↔ i = j := by
        rw [hmap, ← hr, isPM_map_iff]
        constructor
        · intro hPM
          exact (p4_pm i j).mp ⟨fun e => hne (congrArg (edgeEmb r) e), hPM⟩
        · intro e
          exact ((p4_pm i j).mpr e).2
      by_cases hij : i = j
      · rw [if_pos (hiff.mpr hij), hij, Matrix.one_apply_eq]
      · rw [if_neg (fun hh => hij (hiff.mp hh)), Matrix.one_apply_ne hij]
  -- the determinant of the minor is a polynomial that is homogeneous for the torus
  have hpoly : (fun z => (Gm z).det) ∈ Gen.polyAlg (Edge 14) F := by
    have : (fun z => (Gm z).det) = ∑ σ : Equiv.Perm (Fin 6),
        algebraMap F ((Edge 14 → F) → F) ((Equiv.Perm.sign σ : ℤ) : F)
          * ∏ i, fun z => coefH 2 univ z ((Gen.E (ed (σ i)) : Edge 14 → F) + Gen.E (fd i)) := by
      funext z
      rw [Matrix.det_apply']
      simp [hG, Finset.sum_apply, Finset.prod_apply]
    rw [this]
    exact sum_mem fun σ _ => mul_mem (Subalgebra.algebraMap_mem _ _)
      (prod_mem fun i _ => coefH_mem 2 univ _)
  have hhom : Gen.Hom wS (∑ i, wS (ed i) + ∑ j, wS (fd j)) (6 * WR (univ : Finset (Fin 14)))
      (fun z : Edge 14 → F => (Gm z).det) := by
    intro t z
    have hmat : diagonal (fun i => t ^ wS (ed i)) * Gm (Gen.τ wS t z)
        * diagonal (fun j => t ^ wS (fd j)) = t ^ WR (univ : Finset (Fin 14)) • Gm z := by
      ext i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
      have := hess_hom (F := F) (ed i) (fd j) t z
      rw [hG, hG]
      rw [pow_add] at this
      linear_combination this
    have hd := congrArg Matrix.det hmat
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
      Matrix.det_smul, Fintype.card_fin, Finset.prod_pow_eq_pow_sum,
      Finset.prod_pow_eq_pow_sum] at hd
    show t ^ (∑ i, wS (ed i) + ∑ j, wS (fd j)) * (Gm (Gen.τ wS t z)).det
      = t ^ (6 * WR (univ : Finset (Fin 14))) * (Gm z).det
    rw [pow_add, pow_mul']
    linear_combination hd
  -- so the minor is nonsingular at some point of `K`
  obtain ⟨z, hz, hdet⟩ : ∃ z ∈ K S, (Gm z).det ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 := Gen.torus wS wS_injective (K S) hpoly hhom hall (ind M)
    rw [sum_ind hMS] at h0
    simp only [hval, Matrix.det_one] at h0
    exact one_ne_zero h0
  have key := krylov_bound_7_B S.b S.c S.D (hpol S hz)
    (fun i => (Gen.E (ed i) : Edge 14 → F)) (fun j => (Gen.E (fd j) : Edge 14 → F))
    (hN.lin z (hb S hz) (hc S hz) (Fin 6) _) (by
      intro a ha
      apply Matrix.eq_zero_of_vecMul_eq_zero hdet
      funext j
      simp only [vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← ha j]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hess_unit S hz, hG])
  rw [finrank_V7, Fintype.card_fin] at key
  exact key

/-- A matching of size `4` among the pivots contradicts a codimension of at most `2`. -/
theorem cubic4 (h2 : (2 : F) ≠ 0) {N : ℕ} (hN : Budget7 S.b S.c S.D N)
    (h : HasMatching (Gen.pivots wS (K S)) 4) (hc93 : N + finrank F (K S) ≤ 93) : False := by
  obtain ⟨M, hMS, hcard, hM⟩ := h
  have hfree : (free M).card = 6 := by
    have := hM.card_free
    omega
  obtain ⟨r, hr⟩ := exists_emb (free M) hfree
  obtain ⟨q, L, hrank, hker⟩ := exists_codim_map_B S.b S.c S.D hN.id
  have hrank' : ∀ z ∈ K S, finrank F (LinearMap.range (L z)) ≤ 2 := by
    intro z hz
    have h1 : finrank F (LinearMap.range (L z)) + finrank F (Edge 14 → F)
        ≤ N + finrank F (K S) := hrank z (hb S hz) (hc S hz)
    rw [finrank_V7] at h1
    omega
  obtain ⟨Y, hdim, hY⟩ := Gen.torus_codim wS wS_injective (K S) L 2 hrank'
    (coefH 3 univ) (W := WR (univ : Finset (Fin 14)))
    (fun Z Yp => ⟨coefH 3 univ Z Yp, fun t => coefH_eval 3 univ Z Yp t⟩)
    (fun t z y => coefH_bihom 3 univ t z y)
    (fun z hz y hzy => by
      obtain ⟨w, hbw, hcw⟩ := hker z y hzy
      rw [(coefs S hz y).2.2]
      exact pointwise_cubic_gen S.b S.c S.D (hb S hz) (hc S hz) (hlow4 S) 2 rfl h2 hbw hcw)
    (ind M)
  have hY' : ∀ y ∈ Y, hafOn (free M) y = 0 := by
    intro y hy
    have := hY y hy
    rwa [sum_ind hMS, coefH_matching 3 M hM (by omega)] at this
  -- at most two edges are not pivots of `Y`
  have hT := Gen.finrank_le_card_pivots wS Y
  rw [card_edge14] at hdim
  have hcompl : (univ \ Gen.pivots wS Y).card ≤ 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_edge14]
    omega
  -- one of three disjoint perfect matchings of the free vertices consists of pivots
  let B' : Fin 3 → Finset (Edge 14) := fun i => (B6 i).map (edgeEmb r)
  have hB'pm : ∀ i, IsPM (free M) (B' i) := fun i => by
    have := (isPM_map_iff r (B6 i)).mpr (B6_pm i)
    rwa [hr] at this
  have hB'disj : ∀ i j, i ≠ j → Disjoint (B' i) (B' j) := fun i j hij =>
    (Finset.disjoint_map (edgeEmb r)).mpr (B6_disjoint i j hij)
  obtain ⟨i, hi⟩ : ∃ i, B' i ⊆ Gen.pivots wS Y := by
    by_contra hnone
    push Not at hnone
    have hex : ∀ i, ∃ e ∈ B' i, e ∉ Gen.pivots wS Y := fun i =>
      Finset.not_subset.mp (hnone i)
    choose e he hne using hex
    have hinj : Function.Injective e := by
      intro i j hij
      by_contra hne'
      exact Finset.disjoint_left.mp (hB'disj i j hne') (he i) (hij ▸ he j)
    have hsub : (univ.image e) ⊆ univ \ Gen.pivots wS Y := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hne i⟩
    have h3 : (univ.image e).card = 3 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have := Finset.card_le_card hsub
    omega
  have h0 := Gen.torus wS wS_injective Y (hafOn_mem (free M)) (hafOn_hom (free M)) hY'
    (ind (B' i))
  rw [sum_ind hi, hafOn_ind _ _ (by rw [Finset.card_map, B6_card, hfree])] at h0
  simp only [hB'pm i, if_true] at h0
  exact one_ne_zero h0

/-- The Erdős–Gallai bounds for graphs on 14 vertices that the proof uses. -/
def EG14 : Prop := ∀ T : Finset (Edge 14),
  (¬ HasMatching T 6 → T.card ≤ 55) ∧ (¬ HasMatching T 5 → T.card ≤ 46)
    ∧ (¬ HasMatching T 4 → T.card ≤ 36)

include S in
/-- The dimension bound `N` of the Schur data of the hafnian of order 14 is at least `48`. -/
theorem card_ge_48_B (hEG : EG14) (h2 : (2 : F) ≠ 0) {N : ℕ} (hN : Budget7 S.b S.c S.D N) :
    48 ≤ N := by
  by_contra hlt
  have hdim : finrank F (Edge 14 → F) + 2 * Fintype.card (Fin 0)
      ≤ N + finrank F (K S) :=
    krylov_bound_7_B S.b S.c S.D (hpol S (z := 0) (zero_mem _)) (κ := Fin 0)
      Fin.elim0 Fin.elim0
      (hN.lin _ (hb S (z := 0) (zero_mem _)) (hc S (z := 0) (zero_mem _)) (Fin 0) Fin.elim0)
      (fun a _ => Subsingleton.elim _ _)
  rw [finrank_V7] at hdim
  simp only [Fintype.card_fin, mul_zero, add_zero] at hdim
  have hds := Gen.finrank_le_card_pivots wS (K S)
  obtain ⟨e5, e4, e3⟩ := hEG (Gen.pivots wS (K S))
  have h55 := e5 (no6 S)
  by_cases h5 : HasMatching (Gen.pivots wS (K S)) 5
  · have := rank5 S hN h5
    omega
  · have h46 := e4 h5
    by_cases h4 : HasMatching (Gen.pivots wS (K S)) 4
    · exact cubic4 S h2 hN h4 (by omega)
    · have h36 := e3 h4
      omega

end Schur

/-! ### Lower bounds, given the Erdős–Gallai bounds on 14 vertices -/

theorem haf7_zero : haf 7 (0 : Edge 14 → F) = 0 := by
  have := haf_smul 7 (0 : F) (0 : Edge 14 → F)
  simpa using this

/-- Regular determinantal representations of the hafnian of order 14 have size at least
`49`, given `EG14`. -/
theorem rdc_haf14_ge_49_of (hEG : EG14) [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : (Edge 14 → F) →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hdet : ∀ X, (A₀ + A₁ X).det = haf 7 X) (hreg : A₀.rank + 1 = m) : 49 ≤ m := by
  obtain ⟨ι, _, _, hcard, ⟨S⟩⟩ :=
    schur_normal_form_hom (V := Edge 14 → F) (d := 7) (by norm_num)
      (haf 7 : (Edge 14 → F) → F) (haf_smul 7) A₀ A₁ hdet hreg
  have := card_ge_48_B S hEG h2 (budget7_ord S.b S.c S.D (fun z hbz hcz =>
    hpol S (z := z) ⟨LinearMap.mem_ker.mpr hbz, LinearMap.mem_ker.mpr hcz⟩))
  omega

/-- The same for `det (A₀ + A₁ X) = c * haf X` with `c ≠ 0`. -/
theorem rdc_haf14_ge_49_scaled_of (hEG : EG14) [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : (Edge 14 → F) →ₗ[F] Matrix (Fin m) (Fin m) F)
    (c : F) (hc : c ≠ 0)
    (hdet : ∀ X, (A₀ + A₁ X).det = c * haf 7 X) (hreg : A₀.rank + 1 = m) : 49 ≤ m := by
  have hm : 0 < m := by omega
  let i0 : Fin m := ⟨0, hm⟩
  let Dg : Matrix (Fin m) (Fin m) F := diagonal (fun i => if i = i0 then c⁻¹ else 1)
  have hD : Dg.det = c⁻¹ := by simp [Dg, det_diagonal]
  apply rdc_haf14_ge_49_of hEG h2 (Dg * A₀) ((LinearMap.mulLeft F Dg).comp A₁)
  · intro X
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← mul_add, det_mul, hD, hdet, inv_mul_cancel_left₀ hc]
  · rw [rank_mul_eq_right_of_isUnit_det _ _ (by rw [hD]; exact (inv_ne_zero hc).isUnit)]
    exact hreg

/-- Branching programs for the hafnian of order 14 have at least `50` vertices, given
`EG14`. -/
theorem abp_haf14_ge_50_of (hEG : EG14) [Infinite F] (h2 : (2 : F) ≠ 0) {s : ℕ} (hs : 2 ≤ s)
    (P : ABP (Edge 14 → F) F s) (heval : ∀ X, P.eval hs X = haf 7 X) : 50 ≤ s := by
  obtain ⟨m, A₀, A₁, rfl, hdet, hreg⟩ :=
    P.exists_regular_det hs (by rw [heval, haf7_zero])
  have := rdc_haf14_ge_49_scaled_of hEG h2 A₀ A₁ ((-1) ^ m) (pow_ne_zero m (by simp))
    (fun X => by rw [hdet, heval]) hreg
  omega

/-- Symmetric regular determinantal representations of the hafnian of order 14 have size at
least `97`, given `EG14`. -/
theorem rsdc_haf14_ge_97_of (hEG : EG14) [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : (Edge 14 → F) →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ X, (A₁ X)ᵀ = A₁ X)
    (hdet : ∀ X, (A₀ + A₁ X).det = haf 7 X) (hreg : A₀.rank + 1 = m) : 97 ≤ m := by
  obtain ⟨ι, _, _, hcard, S, M, hM, hinj, hcM, hDM⟩ :=
    symm_schur_normal_form (V := Edge 14 → F) (d := 7) h2 (by norm_num)
      (haf 7 : (Edge 14 → F) → F) (haf_smul 7) A₀ A₁ hsym₀ hsym₁ hdet hreg
  have := card_ge_48_B S hEG h2 (budget7_sym S.b S.c S.D M hcM hDM h2 hM hinj
    (fun z hbz hcz =>
      hpol S (z := z) ⟨LinearMap.mem_ker.mpr hbz, LinearMap.mem_ker.mpr hcz⟩))
  omega

end Hafnian
