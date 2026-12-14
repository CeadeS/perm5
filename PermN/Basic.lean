/-
Basic toolkit for the `n × n` permanent:
finite differences, torus weights, polynomial functions, symmetries.
-/
import Mathlib

open Matrix Finset

namespace PermN

/-- `n × n` matrices. -/
abbrev Mn (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R

/-- A cell (row, column) of an `n × n` matrix. -/
abbrev Cell (n : ℕ) := Fin n × Fin n

section CommRing

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Elementary matrix with a single `1` at the cell `p`. -/
def E (p : Cell n) : Mn n R := Matrix.single p.1 p.2 1

theorem E_apply (p : Cell n) (i j : Fin n) :
    (E p : Mn n R) i j = if p.1 = i ∧ p.2 = j then 1 else 0 := by
  simp only [E, Matrix.single, Matrix.of_apply]

/-- Finite difference in the direction of the cell `p`. -/
def Δ (p : Cell n) (f : Mn n R → R) : Mn n R → R := fun z => f (z + E p) - f z

/-- `f` is affine in every single matrix entry. -/
def AffEntry (f : Mn n R → R) : Prop :=
  ∀ (p : Cell n) (z : Mn n R) (s : R), f (z + s • E p) = f z + s * Δ p f z

theorem affEntry_permanent : AffEntry (permanent : Mn n R → R) := by
  intro p z s
  simp only [Δ, permanent]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have key : ∀ u : R, ∏ i, (z + u • (E p : Mn n R)) (σ i) i
      = (z (σ p.2) p.2 + u * (if p.1 = σ p.2 then 1 else 0))
        * ∏ i ∈ ({p.2} : Finset (Fin n))ᶜ, z (σ i) i := by
    intro u
    rw [Fintype.prod_eq_mul_prod_compl p.2]
    congr 1
    · simp [E_apply]
    · refine Finset.prod_congr rfl fun i hi => ?_
      have : p.2 ≠ i := by
        intro h; simp [h] at hi
      simp [E_apply, this]
  have h1 := key s
  have h2 := key 1
  have h0 : ∏ i, z (σ i) i
      = z (σ p.2) p.2 * ∏ i ∈ ({p.2} : Finset (Fin n))ᶜ, z (σ i) i :=
    Fintype.prod_eq_mul_prod_compl p.2 _
  simp only [one_smul] at h2
  rw [h1, h2, h0]; ring

theorem AffEntry.diff {f : Mn n R → R} (hf : AffEntry f) (q : Cell n) : AffEntry (Δ q f) := by
  intro p z s
  have a1 := hf p (z + E q) s
  have a2 := hf p z s
  simp only [PermN.Δ] at *
  rw [add_right_comm z (s • E p) (E q), add_right_comm z (E p) (E q)]
  linear_combination a1 - a2

/-- Two-step expansion of an entrywise affine function. -/
theorem AffEntry.two {f : Mn n R → R} (hf : AffEntry f) (p q : Cell n) (z : Mn n R) (s u : R) :
    f (z + s • E p + u • E q) = f z + s * Δ p f z + u * (Δ q f z + s * Δ p (Δ q f) z) := by
  have a1 := hf q (z + s • E p) u
  have a2 := hf p z s
  have a3 := (hf.diff q) p z s
  rw [a1, a3, a2]

/-- Three-step expansion of an entrywise affine function. -/
theorem AffEntry.three {f : Mn n R → R} (hf : AffEntry f) (p q r : Cell n) (z : Mn n R) (s u v : R) :
    f (z + s • E p + u • E q + v • E r)
      = f z + s * Δ p f z + u * (Δ q f z + s * Δ p (Δ q f) z)
        + v * (Δ r f z + s * Δ p (Δ r f) z
          + u * (Δ q (Δ r f) z + s * Δ p (Δ q (Δ r f)) z)) := by
  have a1 := hf r (z + s • E p + u • E q) v
  have a2 := hf.two p q z s u
  have a3 := (hf.diff r).two p q z s u
  rw [a1, a3, a2]

/-! ### Torus weights -/

/-- The weight `w(i,j) = i + n j` (0-based), pairwise distinct on the `n²` cells. -/
def wt (p : Cell n) : ℕ := p.1.val + n * p.2.val

theorem wt_injective : Function.Injective (wt : Cell n → ℕ) := by
  intro p q h
  obtain ⟨i, j⟩ := p
  obtain ⟨i', j'⟩ := q
  simp only [wt] at h
  have hi := i.isLt
  have hi' := i'.isLt
  have h1 : i.val = i'.val := by
    have := congrArg (· % n) h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] using this
  have h2 : j.val = j'.val := by
    rw [h1] at h
    exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h)
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

theorem wt_lt (p : Cell n) : wt p < n * n := by
  obtain ⟨i, j⟩ := p
  simp only [wt]
  have hi := i.isLt
  have hj := j.isLt
  have : n * (j.val + 1) ≤ n * n := Nat.mul_le_mul_left n hj
  rw [Nat.mul_add] at this
  omega

/-- The torus action `X_{ij} ↦ t^{w(i,j)} X_{ij}`. -/
def τ (t : R) (z : Mn n R) : Mn n R := Matrix.of fun i j => t ^ wt (i, j) * z i j

theorem τ_apply (t : R) (z : Mn n R) (i j : Fin n) : τ t z i j = t ^ wt (i, j) * z i j := rfl

theorem τ_add (t : R) (z z' : Mn n R) : τ t (z + z') = τ t z + τ t z' := by
  ext i j; simp [τ_apply, mul_add]

theorem τ_E (t : R) (p : Cell n) : τ t (E p : Mn n R) = t ^ wt p • E p := by
  ext i j
  simp only [τ_apply, E_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : p.1 = i ∧ p.2 = j
  · obtain ⟨rfl, rfl⟩ := h; simp
  · simp [h]

/-- The weight of the permanent: `∑ i + n ∑ j`. -/
def Wn (n : ℕ) : ℕ := (∑ i : Fin n, (i : ℕ)) + n * ∑ i : Fin n, (i : ℕ)

/-- Weighted homogeneity: `t^a f(τ_t z) = t^b f(z)`. -/
def Hom (a b : ℕ) (f : Mn n R → R) : Prop :=
  ∀ (t : R) (z : Mn n R), t ^ a * f (τ t z) = t ^ b * f z

theorem hom_permanent : Hom 0 (Wn n) (permanent : Mn n R → R) := by
  intro t z
  simp only [permanent, pow_zero, one_mul, Finset.mul_sum, τ_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  congr 2
  simp only [wt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ i : Fin n, ((σ i : Fin n) : ℕ) = ∑ i : Fin n, (i : ℕ) :=
    Equiv.sum_comp σ (fun i : Fin n => (i : ℕ))
  rw [h1, Wn]

/-! ### Polynomial functions -/

/-- Coordinate function of a cell. -/
def coord (p : Cell n) : Mn n R → R := fun z => z p.1 p.2

/-- The algebra of polynomial functions on `n × n` matrices. -/
def polyAlg (n : ℕ) (R : Type*) [CommRing R] : Subalgebra R (Mn n R → R) :=
  Algebra.adjoin R (Set.range coord)

theorem coord_mem (p : Cell n) : (coord p : Mn n R → R) ∈ polyAlg n R :=
  Algebra.subset_adjoin ⟨p, rfl⟩

theorem permanent_mem : (permanent : Mn n R → R) ∈ polyAlg n R := by
  have : (permanent : Mn n R → R) = ∑ σ : Equiv.Perm (Fin n), ∏ i, coord (σ i, i) := by
    funext z
    simp [permanent, coord, Finset.sum_apply, Finset.prod_apply]
  rw [this]
  exact sum_mem fun σ _ => prod_mem fun i _ => coord_mem _

theorem shift_mem {f : Mn n R → R} (hf : f ∈ polyAlg n R) (c : Mn n R) :
    (fun z => f (z + c)) ∈ polyAlg n R := by
  unfold polyAlg at hf ⊢
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    have : (fun z : Mn n R => coord p (z + c))
        = coord p + algebraMap R (Mn n R → R) (c p.1 p.2) := by
      funext z; simp [coord]
    rw [this]
    exact add_mem (coord_mem p) (Subalgebra.algebraMap_mem _ _)
  | algebraMap r => exact Subalgebra.algebraMap_mem _ r
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem Δ_mem {f : Mn n R → R} (hf : f ∈ polyAlg n R) (p : Cell n) : Δ p f ∈ polyAlg n R :=
  sub_mem (shift_mem hf (E p)) hf

/-- Substituting one-variable polynomials into a polynomial function gives a polynomial. -/
theorem exists_poly_of_mem {f : Mn n R → R} (hf : f ∈ polyAlg n R) (Zp : Cell n → Polynomial R) :
    ∃ G : Polynomial R, ∀ t, G.eval t = f (Matrix.of fun i j => (Zp (i, j)).eval t) := by
  unfold polyAlg at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    exact ⟨Zp p, fun t => rfl⟩
  | algebraMap r => exact ⟨Polynomial.C r, fun t => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨G, hG⟩ := hx
    obtain ⟨H, hH⟩ := hy
    exact ⟨G + H, fun t => by simp [hG, hH]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨G, hG⟩ := hx
    obtain ⟨H, hH⟩ := hy
    exact ⟨G * H, fun t => by simp [hG, hH]⟩

theorem det_mem {κ : Type*} [Fintype κ] [DecidableEq κ] (g : κ → κ → Mn n R → R)
    (hg : ∀ i j, g i j ∈ polyAlg n R) :
    (fun z => det (Matrix.of fun i j => g i j z)) ∈ polyAlg n R := by
  have : (fun z => det (Matrix.of fun i j => g i j z))
      = ∑ σ : Equiv.Perm κ, ((Equiv.Perm.sign σ : ℤ) : Mn n R → R) * ∏ i, g (σ i) i := by
    funext z
    simp [Matrix.det_apply', Finset.sum_apply, Finset.prod_apply]
  rw [this]
  exact sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => hg _ _)

theorem det_hom {κ : Type*} [Fintype κ] [DecidableEq κ] (g : κ → κ → Mn n R → R)
    (wP wQ : κ → ℕ) (hg : ∀ i j, Hom (wP i + wQ j) (Wn n) (g i j)) :
    Hom (∑ i, wP i + ∑ j, wQ j) (Wn n * Fintype.card κ)
      (fun z => det (Matrix.of fun i j => g i j z)) := by
  intro t z
  show t ^ (∑ i, wP i + ∑ j, wQ j) * det (Matrix.of fun i j => g i j (τ t z))
    = t ^ (Wn n * Fintype.card κ) * det (Matrix.of fun i j => g i j z)
  have e1 : t ^ (∑ i, wP i + ∑ j, wQ j) * det (Matrix.of fun i j => g i j (τ t z))
      = det (Matrix.of fun i j => t ^ wP i *
          (Matrix.of fun i j => t ^ wQ j * (Matrix.of fun i j => g i j (τ t z)) i j) i j) := by
    rw [det_mul_column, det_mul_row, pow_add, Finset.prod_pow_eq_pow_sum,
      Finset.prod_pow_eq_pow_sum]
    ring
  have e2 : (Matrix.of fun i j => t ^ wP i *
          (Matrix.of fun i j => t ^ wQ j * (Matrix.of fun i j => g i j (τ t z)) i j) i j)
      = t ^ Wn n • (Matrix.of fun i j => g i j z) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    have := hg i j t z
    rw [pow_add] at this
    linear_combination this
  rw [e1, e2, det_smul, pow_mul]

/-- Polynomial, entrywise affine, weighted homogeneous functions. -/
structure Good (a b : ℕ) (f : Mn n R → R) : Prop where
  poly : f ∈ polyAlg n R
  aff : AffEntry f
  hom : Hom a b f

theorem good_permanent : Good 0 (Wn n) (permanent : Mn n R → R) :=
  ⟨permanent_mem, affEntry_permanent, hom_permanent⟩

theorem Good.diff {a b : ℕ} {f : Mn n R → R} (hf : Good a b f) (p : Cell n) :
    Good (a + wt p) b (Δ p f) := by
  refine ⟨Δ_mem hf.poly p, hf.aff.diff p, ?_⟩
  intro t z
  have h1 := hf.hom t (z + E p)
  have h0 := hf.hom t z
  have haff := hf.aff p (τ t z) (t ^ wt p)
  rw [τ_add, τ_E] at h1
  simp only [PermN.Δ] at haff ⊢
  rw [pow_add]
  linear_combination h1 - h0 - t ^ a * haff

/-! ### Row/column permutations -/

theorem E_submatrix (ρ γ : Equiv.Perm (Fin n)) (p : Cell n) :
    (E (ρ p.1, γ p.2) : Mn n R).submatrix ρ γ = E p := by
  ext i j
  simp [E_apply]

theorem permanent_submatrix (ρ γ : Equiv.Perm (Fin n)) (z : Mn n R) :
    (z.submatrix ρ γ).permanent = z.permanent := by
  have : z.submatrix ρ γ = ((z.submatrix ρ id).submatrix id γ) := by
    ext i j; rfl
  rw [this, permanent_permute_rows, permanent_permute_cols]

/-- Transport of finite differences along a row/column permutation. -/
theorem Δ_submatrix (ρ γ : Equiv.Perm (Fin n)) {g g' : Mn n R → R}
    (h : ∀ z, g (z.submatrix ρ γ) = g' z) (p : Cell n) (z : Mn n R) :
    Δ p g (z.submatrix ρ γ) = Δ (ρ p.1, γ p.2) g' z := by
  have e : (z + E (ρ p.1, γ p.2)).submatrix ρ γ = z.submatrix ρ γ + E p := by
    rw [← E_submatrix ρ γ p]; rfl
  simp only [Δ]
  rw [← h, ← h, e]

end CommRing

/-! ### Base change from `ℤ` -/

section Cast

variable {n : ℕ} {F : Type*} [CommRing F]

/-- `g'` is the base change of the integer function `g`. -/
def IsCast (g : Mn n ℤ → ℤ) (g' : Mn n F → F) : Prop :=
  ∀ z : Mn n ℤ, g' (z.map (Int.cast : ℤ → F)) = ((g z : ℤ) : F)

theorem isCast_permanent : IsCast permanent (permanent : Mn n F → F) := by
  intro z
  simp [permanent, Matrix.map_apply]

theorem IsCast.diff {g : Mn n ℤ → ℤ} {g' : Mn n F → F} (h : IsCast g g') (p : Cell n) :
    IsCast (Δ p g) (Δ p g') := by
  intro z
  have hE : (E p : Mn n F) = (E p : Mn n ℤ).map (Int.cast : ℤ → F) := by
    ext i j
    by_cases h : p.1 = i ∧ p.2 = j <;> simp [E_apply, Matrix.map_apply, h]
  have hadd : z.map (Int.cast : ℤ → F) + (E p : Mn n ℤ).map (Int.cast : ℤ → F)
      = (z + E p).map (Int.cast : ℤ → F) := by
    ext i j; simp [Matrix.map_apply]
  simp only [PermN.Δ]
  rw [hE, hadd, h, h]
  push_cast
  ring

end Cast

/-! ### A kernel-friendly recursive permanent over `ℤ` -/

/-- Laplace-type expansion along column `0`. -/
theorem permanent_succ {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    M.permanent = ∑ p : Fin (n + 1), M p 0 *
      permanent (Matrix.of fun a x : Fin n => M (Equiv.swap 0 p a.succ) x.succ) := by
  simp only [permanent]
  rw [← (Equiv.Perm.decomposeFin (n := n)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fin.prod_univ_succ]
  simp [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ]

/-- Recursive permanent for integer matrices (with zero short-cut). -/
def permRec : (n : ℕ) → Matrix (Fin n) (Fin n) ℤ → ℤ
  | 0, _ => 1
  | n + 1, M => ((List.finRange (n + 1)).map fun p =>
      if M p 0 = 0 then 0
      else M p 0 * permRec n (fun a x => M (Equiv.swap 0 p a.succ) x.succ)).sum

theorem permanent_eq_permRec : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ),
    M.permanent = permRec n M
  | 0, M => by simp [permRec, permanent]
  | n + 1, M => by
    rw [permanent_succ, permRec, Fin.sum_univ_def]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    split_ifs with h
    · simp [h]
    · rw [permanent_eq_permRec n]; rfl

end PermN
