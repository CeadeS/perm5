/-
The three steps of the argument for the hafnian, for an arbitrary number `m` of vertices and
an arbitrary subspace `K` of the edge space:

* if the coefficient of `lam` vanishes on `K`, the pivots contain no matching that leaves
  two vertices free;
* a matching among the pivots that leaves four vertices free gives a nonsingular Hessian
  minor of size `6`;
* a matching among the pivots that leaves six vertices free contradicts a subspace of
  codimension at most `2` on which the coefficient of `lam ^ 3` vanishes.
-/
import Hafnian.Shift

open Matrix Finset Module Polynomial PermN

noncomputable section

namespace Hafnian

variable {F : Type*} [Field F] [Infinite F] {m : ℕ} (K : Submodule F (Edge m → F))

/-- The pivots of `K` contain no matching that leaves two vertices free. -/
theorem gen_no_matching (hK1 : ∀ z ∈ K, ∀ y, coefH 1 univ z y = 0) (t : ℕ)
    (ht : 2 * (t + 1) = m) : ¬ HasMatching (Gen.pivots wS K) t := by
  rintro ⟨M, hMS, hcard, hM⟩
  have hfree : (free M).card = 2 := by
    have := hM.card_free
    omega
  obtain ⟨r, hr⟩ := exists_emb (free M) hfree
  let e₀ : Edge m := edgeEmb r ⟨(0, 1), by decide⟩
  have hPM : IsPM (free M) {e₀} := by
    have h1 : IsPM (univ : Finset (Fin 2)) {⟨(0, 1), by decide⟩} := by
      unfold IsPM
      simp only [ExistsUnique]
      decide
    have h2 := (isPM_map_iff r {⟨(0, 1), by decide⟩}).mpr h1
    rwa [hr, Finset.map_singleton] at h2
  have h := Gen.torus wS wS_injective K (coefH_mem 1 univ (Gen.E e₀)) (grad_hom e₀)
    (fun z hz => hK1 z hz _) (ind M)
  rw [sum_ind hMS, coefH_matching 1 M hM (by omega), E_eq_ind, hafOn_ind _ _ (by simp [hfree]),
    if_pos hPM] at h
  exact one_ne_zero h

set_option maxRecDepth 8000 in
/-- A matching among the pivots that leaves four vertices free gives a nonsingular Hessian
minor of size `6` at a point of `K`. -/
theorem gen_minor6 (t : ℕ) (ht : 2 * (t + 2) = m) (h : HasMatching (Gen.pivots wS K) t) :
    ∃ (ed fd : Fin 6 → Edge m) (z : Edge m → F), z ∈ K ∧ (Matrix.of fun i j =>
      coefH 2 univ z ((Gen.E (ed i) : Edge m → F) + Gen.E (fd j))).det ≠ 0 := by
  obtain ⟨M, hMS, hcard, hM⟩ := h
  have hfree : (free M).card = 4 := by
    have := hM.card_free
    omega
  obtain ⟨r, hr⟩ := exists_emb (free M) hfree
  let ed : Fin 6 → Edge m := fun i => edgeEmb r (p4 i)
  let fd : Fin 6 → Edge m := fun j => edgeEmb r (p4 j.rev)
  let Gm : (Edge m → F) → Matrix (Fin 6) (Fin 6) F := fun z =>
    Matrix.of fun i j => coefH 2 univ z ((Gen.E (ed i) : Edge m → F) + Gen.E (fd j))
  have hG : ∀ z i j, Gm z i j
      = coefH 2 univ z ((Gen.E (ed i) : Edge m → F) + Gen.E (fd j)) := fun _ _ _ => rfl
  -- the minor at the indicator of `M` is the identity matrix
  have hval : Gm (ind M) = 1 := by
    ext i j
    rw [hG, coefH_matching 2 M hM (by omega)]
    by_cases hne : ed i = fd j
    · have hp : p4 i = p4 j.rev := (edgeEmb r).injective hne
      have hij : i ≠ j := fun e => ((p4_pm i j).mpr e).1 hp
      rw [Matrix.one_apply_ne hij, hne]
      have h2e : (Gen.E (fd j) : Edge m → F) + Gen.E (fd j) = (2 : F) • ind {fd j} := by
        rw [E_eq_ind, two_smul]
      rw [h2e, hafOn_smul, hafOn_ind _ _ (by rw [Finset.card_singleton, hfree]; norm_num),
        if_neg, mul_zero]
      intro hPM
      have := hPM.card
      rw [Finset.card_singleton, hfree] at this
      omega
    · rw [E_add_E hne, hafOn_ind _ _ (by rw [Finset.card_pair hne, hfree])]
      have hmap : ({ed i, fd j} : Finset (Edge m)) = ({p4 i, p4 j.rev} : Finset (Edge 4)).map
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
  have hpoly : (fun z => (Gm z).det) ∈ Gen.polyAlg (Edge m) F := by
    have : (fun z => (Gm z).det) = ∑ σ : Equiv.Perm (Fin 6),
        algebraMap F ((Edge m → F) → F) ((Equiv.Perm.sign σ : ℤ) : F)
          * ∏ i, fun z => coefH 2 univ z ((Gen.E (ed (σ i)) : Edge m → F) + Gen.E (fd i)) := by
      funext z
      rw [Matrix.det_apply']
      simp [hG, Finset.sum_apply, Finset.prod_apply]
    rw [this]
    exact sum_mem fun σ _ => mul_mem (Subalgebra.algebraMap_mem _ _)
      (prod_mem fun i _ => coefH_mem 2 univ _)
  have hhom : Gen.Hom wS (∑ i, wS (ed i) + ∑ j, wS (fd j)) (6 * WR (univ : Finset (Fin m)))
      (fun z : Edge m → F => (Gm z).det) := by
    intro t z
    have hmat : diagonal (fun i => t ^ wS (ed i)) * Gm (Gen.τ wS t z)
        * diagonal (fun j => t ^ wS (fd j)) = t ^ WR (univ : Finset (Fin m)) • Gm z := by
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
      = t ^ (6 * WR (univ : Finset (Fin m))) * (Gm z).det
    rw [pow_add, pow_mul']
    linear_combination hd
  -- so the minor is nonsingular at some point of `K`
  obtain ⟨z, hz, hdet⟩ : ∃ z ∈ K, (Gm z).det ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 := Gen.torus wS wS_injective K hpoly hhom hall (ind M)
    rw [sum_ind hMS] at h0
    simp only [hval, Matrix.det_one] at h0
    exact one_ne_zero h0
  exact ⟨ed, fd, z, hz, hdet⟩

/-- A matching among the pivots that leaves six vertices free contradicts a codimension of
at most `2`. -/
theorem gen_cubic (t : ℕ) (ht : 2 * (t + 3) = m) {q : ℕ}
    (L : (Edge m → F) →ₗ[F] (Edge m → F) →ₗ[F] (Fin q → F))
    (hrank : ∀ z ∈ K, finrank F (LinearMap.range (L z)) ≤ 2)
    (hC : ∀ z ∈ K, ∀ y, L z y = 0 → coefH 3 univ z y = 0)
    (h : HasMatching (Gen.pivots wS K) t) : False := by
  obtain ⟨M, hMS, hcard, hM⟩ := h
  have hfree : (free M).card = 6 := by
    have := hM.card_free
    omega
  obtain ⟨r, hr⟩ := exists_emb (free M) hfree
  obtain ⟨Y, hdim, hY⟩ := Gen.torus_codim wS wS_injective K L 2 hrank
    (coefH 3 univ) (W := WR (univ : Finset (Fin m)))
    (fun Z Yp => ⟨coefH 3 univ Z Yp, fun t => coefH_eval 3 univ Z Yp t⟩)
    (fun t z y => coefH_bihom 3 univ t z y)
    hC
    (ind M)
  have hY' : ∀ y ∈ Y, hafOn (free M) y = 0 := by
    intro y hy
    have := hY y hy
    rwa [sum_ind hMS, coefH_matching 3 M hM (by omega)] at this
  -- at most two edges are not pivots of `Y`
  have hT := Gen.finrank_le_card_pivots wS Y
  have hcompl : (univ \ Gen.pivots wS Y).card ≤ 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  -- one of three disjoint perfect matchings of the free vertices consists of pivots
  let B' : Fin 3 → Finset (Edge m) := fun i => (B6 i).map (edgeEmb r)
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


end Hafnian
