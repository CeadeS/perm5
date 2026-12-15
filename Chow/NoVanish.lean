/-
The cubic form `∑ i, lam i * x i 0 * x i 1 * x i 2` in `3 k` variables does not vanish on a
large subspace: a subspace on which it vanishes, and whose vectors are zero in the blocks
with `lam i = 0`, has dimension at most twice the number of blocks with `lam i ≠ 0`.

The proof uses the torus degeneration of `PermN/Torus.lean`. The `3 k` variables are placed
in a square matrix so that all monomials of the form have the same weight.
-/
import PermN.Torus

open Matrix Finset Module PermN

namespace Chow

variable {F : Type*} [Field F]

/-- Counting the points of a set in a product by rows. -/
theorem card_filter_prod {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (P : α × β → Prop) [DecidablePred P] :
    (univ.filter P).card = ∑ i : α, (univ.filter fun j : β => P (i, j)).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.card_filter]

/-- The cell of the variable `(i, j)`: columns `0, 1, 2`, rows `i, i, 2 k - 2 i`. -/
def cellOf (k : ℕ) (i : Fin k) (j : Fin 3) : Cell (2 * k + 3) :=
  (⟨if j = 2 then 2 * k - 2 * i.val else i.val, by have := i.isLt; split_ifs <;> omega⟩,
    ⟨j.val, by have := j.isLt; omega⟩)

theorem cellOf_inj {k : ℕ} {i i' : Fin k} {j j' : Fin 3} (h : cellOf k i j = cellOf k i' j') :
    i = i' ∧ j = j' := by
  have h1 := congrArg (fun p : Cell (2 * k + 3) => p.1.val) h
  have h2 := congrArg (fun p : Cell (2 * k + 3) => p.2.val) h
  simp only [cellOf] at h1 h2
  have hj : j = j' := Fin.ext h2
  subst hj
  refine ⟨Fin.ext ?_, rfl⟩
  have := i.isLt
  have := i'.isLt
  split_ifs at h1 <;> omega

theorem wt_cellOf_sum (k : ℕ) (i : Fin k) :
    wt (cellOf k i 0) + wt (cellOf k i 1) + wt (cellOf k i 2) = 2 * k + 3 * (2 * k + 3) := by
  have := i.isLt
  simp [wt, cellOf]
  omega

/-- The embedding of the `3 k` variables into the matrix space. -/
def emb (k : ℕ) : (Fin k → Fin 3 → F) →ₗ[F] Mn (2 * k + 3) F where
  toFun x := Matrix.of fun r c =>
    ∑ i, ∑ j, x i j * (if cellOf k i j = (r, c) then 1 else 0)
  map_add' x y := by
    ext r c
    simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply, add_mul,
      Finset.sum_add_distrib]
  map_smul' s x := by
    ext r c
    simp only [Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
      Finset.mul_sum, RingHom.id_apply]

theorem emb_cellOf (k : ℕ) (x : Fin k → Fin 3 → F) (i : Fin k) (j : Fin 3) :
    emb k x (cellOf k i j).1 (cellOf k i j).2 = x i j := by
  simp only [emb, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    have : cellOf k i j' ≠ cellOf k i j := fun e => hj' (cellOf_inj e).2
    simp [this]
  · simp
  · intro i' _ hi'
    apply Finset.sum_eq_zero
    intro j' _
    have : cellOf k i' j' ≠ cellOf k i j := fun e => hi' (cellOf_inj e).1
    simp [this]
  · simp

theorem emb_support (k : ℕ) (x : Fin k → Fin 3 → F) (p : Cell (2 * k + 3))
    (h : emb k x p.1 p.2 ≠ 0) : ∃ i j, cellOf k i j = p := by
  by_contra hne
  push Not at hne
  apply h
  simp only [emb, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  simp [hne i j]

/-- The cubic form on the matrix space. -/
def cub (k : ℕ) (lam : Fin k → F) (z : Mn (2 * k + 3) F) : F :=
  ∑ i, lam i * z (cellOf k i 0).1 (cellOf k i 0).2 * z (cellOf k i 1).1 (cellOf k i 1).2
    * z (cellOf k i 2).1 (cellOf k i 2).2

theorem cub_mem (k : ℕ) (lam : Fin k → F) : cub k lam ∈ polyAlg (2 * k + 3) F := by
  have : cub k lam = ∑ i, algebraMap F (Mn (2 * k + 3) F → F) (lam i) * coord (cellOf k i 0)
      * coord (cellOf k i 1) * coord (cellOf k i 2) := by
    funext z
    simp [cub, coord, Finset.sum_apply]
  rw [this]
  exact sum_mem fun i _ => mul_mem (mul_mem (mul_mem (Subalgebra.algebraMap_mem _ _)
    (coord_mem _)) (coord_mem _)) (coord_mem _)

theorem cub_hom (k : ℕ) (lam : Fin k → F) :
    Hom 0 (2 * k + 3 * (2 * k + 3)) (cub k lam) := by
  intro t z
  simp only [cub, pow_zero, one_mul, Finset.mul_sum, τ_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← wt_cellOf_sum k i]
  ring

theorem cub_emb (k : ℕ) (lam : Fin k → F) (x : Fin k → Fin 3 → F) :
    cub k lam (emb k x) = ∑ i, lam i * x i 0 * x i 1 * x i 2 := by
  simp only [cub, emb_cellOf]

theorem emb_injective (k : ℕ) : Function.Injective (emb k : (Fin k → Fin 3 → F) →ₗ[F] _) := by
  intro x y h
  funext i j
  rw [← emb_cellOf k x i j, ← emb_cellOf k y i j, h]

open Classical in
/-- **The cubic form does not vanish on a large subspace.** -/
theorem finrank_le_of_cubic_zero [Infinite F] {k : ℕ} (lam : Fin k → F)
    (Y : Submodule F (Fin k → Fin 3 → F))
    (h0 : ∀ y ∈ Y, ∀ i, lam i = 0 → ∀ j, y i j = 0)
    (hY : ∀ y ∈ Y, ∑ i, lam i * y i 0 * y i 1 * y i 2 = 0) :
    finrank F Y ≤ ∑ i : Fin k, if lam i = 0 then 0 else 2 := by
  classical
  set K : Submodule F (Mn (2 * k + 3) F) := Y.map (emb k) with hK
  have hfin : finrank F Y = finrank F K :=
    (Submodule.equivMapOfInjective (emb k) (emb_injective k) Y).finrank_eq
  have htorus := torus K (cub_mem k lam) (cub_hom k lam)
    (by rintro _ ⟨y, hy, rfl⟩; rw [cub_emb]; exact hY y hy)
  -- the pivots, pulled back to the variables
  set T : Finset (Fin k × Fin 3) :=
    univ.filter fun q => cellOf k q.1 q.2 ∈ pivots K with hT
  have hsub : pivots K ⊆ T.image fun q => cellOf k q.1 q.2 := by
    intro p hp
    obtain ⟨v, hv, hv1, -⟩ := mem_pivots.mp hp
    obtain ⟨y, -, rfl⟩ := hv
    obtain ⟨i, j, hij⟩ := emb_support k y p (by rw [hv1]; exact one_ne_zero)
    exact Finset.mem_image.mpr ⟨(i, j), by simp [hT, hij, hp], hij⟩
  have hcard : (pivots K).card ≤ T.card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  -- a block with `lam i = 0` has no pivot
  have hzero : ∀ i, lam i = 0 → ∀ j, (i, j) ∉ T := by
    intro i hi j hmem
    have hp : cellOf k i j ∈ pivots K := by simpa [hT] using hmem
    obtain ⟨v, hv, hv1, -⟩ := mem_pivots.mp hp
    obtain ⟨y, hy, rfl⟩ := hv
    rw [emb_cellOf, h0 y hy i hi j] at hv1
    exact zero_ne_one hv1
  -- a block with `lam i ≠ 0` does not consist of pivots only
  have hthree : ∀ i, lam i ≠ 0 → ¬ ∀ j, (i, j) ∈ T := by
    intro i hi hall
    have hp : ∀ j, cellOf k i j ∈ pivots K := fun j => by simpa [hT] using hall j
    have hz := htorus (fun p => if ∃ j, p = cellOf k i j then 1 else 0)
    have hval : ∀ i' j', (∑ p ∈ pivots K,
        (if ∃ j, p = cellOf k i j then (1 : F) else 0) • E p : Mn (2 * k + 3) F)
          (cellOf k i' j').1 (cellOf k i' j').2 = if i' = i then 1 else 0 := by
      intro i' j'
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E_apply]
      by_cases hii : i' = i
      · subst hii
        rw [Finset.sum_eq_single (cellOf k i' j')]
        · simp
        · intro p _ hpne
          have : ¬ (p.1 = (cellOf k i' j').1 ∧ p.2 = (cellOf k i' j').2) :=
            fun e => hpne (Prod.ext e.1 e.2)
          simp [this]
        · intro hnot
          exact absurd (hp j') hnot
      · simp only [hii, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro p _
        by_cases hpe : p.1 = (cellOf k i' j').1 ∧ p.2 = (cellOf k i' j').2
        · have hpeq : p = cellOf k i' j' := Prod.ext hpe.1 hpe.2
          have : ¬ ∃ j, p = cellOf k i j := by
            rintro ⟨j, hj⟩
            exact hii (cellOf_inj (hpeq.symm.trans hj)).1
          simp [this]
        · simp [hpe]
    rw [cub] at hz
    simp only [hval] at hz
    rw [Finset.sum_eq_single i] at hz
    · simp at hz
      exact hi hz
    · intro i' _ hi'
      simp [hi']
    · simp
  -- counting
  have hcount : T.card ≤ ∑ i : Fin k, if lam i = 0 then 0 else 2 := by
    have e : T.card = ∑ i : Fin k, (univ.filter fun j : Fin 3 => (i, j) ∈ T).card := by
      have := card_filter_prod (fun q : Fin k × Fin 3 => cellOf k q.1 q.2 ∈ pivots K)
      rw [← hT] at this
      rw [this]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      ext j
      simp [hT]
    rw [e]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : lam i = 0
    · simp only [hi, ↓reduceIte]
      have : (univ.filter fun j : Fin 3 => (i, j) ∈ T) = ∅ := by
        ext j
        simp [hzero i hi j]
      simp [this]
    · simp only [hi, ↓reduceIte]
      have hne := hthree i hi
      push Not at hne
      obtain ⟨j0, hj0⟩ := hne
      have hss : (univ.filter fun j : Fin 3 => (i, j) ∈ T) ⊆ univ.erase j0 := by
        intro j hj
        rw [Finset.mem_erase]
        refine ⟨fun e => hj0 (e ▸ (Finset.mem_filter.mp hj).2), Finset.mem_univ _⟩
      have := Finset.card_le_card hss
      simpa using this
  have := finrank_le_card_pivots K
  omega

end Chow
