/-
# The height bounds of Eagon–Northcott and Kutz

* **Eagon–Northcott (1962).** Over a Noetherian ring every prime ideal minimal over the minors
  of size `t ≥ 1` of an `m × n` matrix has height at most `(m - t + 1) * (n - t + 1)`.
* **Kutz (1974).** If the matrix is square and symmetric, such a prime `P` with `2 ∉ P` has
  height at most `(m - t + 2).choose 2`.

The proof is by induction on `t` and uses neither localization nor catenarity.
* If some entry `u` of `A` is not in `P`, one moves it to the position `(0, 0)`.
  Row and column operations give `E * A * F = diag (u, u • A')`, where
  `A' = u • T - c * b` is the Schur complement scaled by `u`. Hence for primes `Q` with `u ∉ Q`
  the minors of size `t + 1` of `A` lie in `Q` iff the minors of size `t` of `A'` do.
* If every entry of `A` is in `P`, one passes to `A + X • E₀₀` over `R[X]`, where `P[X]` is
  again minimal, by Krull's height theorem in the quotient, for every `t ≥ 2`.

This file imports only `Determinantal.Minors` (and hence only Mathlib).
-/
import Determinantal.Minors

open Matrix Finset

namespace Determinantal

variable {R : Type*} [CommRing R]

/-! ### Primes of `R` and of `R[X]` -/

section PolyHeight

open Polynomial

theorem comap_map_C (P : Ideal R) : (P.map (C : R →+* R[X])).comap C = P := by
  ext a
  rw [Ideal.mem_comap, Ideal.mem_map_C_iff]
  constructor
  · intro h; simpa using h 0
  · intro h n; rw [coeff_C]; split_ifs
    · exact h
    · exact P.zero_mem

/-- `P.height ≤ P[X].height`: a strictly increasing chain of primes below `P` lifts along
`p ↦ p.map C` to a chain of the same length below `P[X]`. -/
theorem height_le_height_map_C (P : Ideal R) [hP : P.IsPrime] :
    P.height ≤ (P.map (C : R →+* R[X])).height := by
  let f : PrimeSpectrum R → PrimeSpectrum R[X] := fun p =>
    ⟨p.asIdeal.map C, by have := p.isPrime; infer_instance⟩
  have hf : StrictMono f := by
    intro p q hpq
    refine lt_of_le_of_ne (show (f p).asIdeal ≤ (f q).asIdeal from Ideal.map_mono hpq.le) ?_
    intro h
    apply hpq.ne
    ext1
    have := congrArg (fun x : PrimeSpectrum R[X] => x.asIdeal.comap C) h
    simpa only [f, comap_map_C] using this
  have := Order.height_le_height_apply_of_strictMono f hf ⟨P, hP⟩
  rwa [← PrimeSpectrum.height_eq_orderHeight, ← PrimeSpectrum.height_eq_orderHeight] at this

end PolyHeight

/-! ### The pivot step -/

section Pivot

variable {a b : ℕ} (S : Matrix (Fin (a + 1)) (Fin (b + 1)) R)

/-- The Schur complement of the entry `S 0 0`, multiplied by `S 0 0`. -/
def schur : Matrix (Fin a) (Fin b) R :=
  Matrix.of fun i j => S 0 0 * S i.succ j.succ - S i.succ 0 * S 0 j.succ

/-- The row operations. -/
def rowOp : Matrix (Fin (a + 1)) (Fin (a + 1)) R :=
  Matrix.of fun i k =>
    if i = 0 then (if k = 0 then 1 else 0) else if k = 0 then -S i 0 else if i = k then S 0 0 else 0

/-- The column operations. -/
def colOp : Matrix (Fin (b + 1)) (Fin (b + 1)) R :=
  Matrix.of fun k j =>
    if j = 0 then (if k = 0 then 1 else 0) else if k = 0 then -S 0 j else if k = j then S 0 0 else 0

theorem rowOp_mul_zero (j : Fin (b + 1)) : (rowOp S * S) 0 j = S 0 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp [rowOp, Fin.succ_ne_zero]

theorem rowOp_mul_succ (i : Fin a) (j : Fin (b + 1)) :
    (rowOp S * S) i.succ j = S 0 0 * S i.succ j - S i.succ 0 * S 0 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp only [rowOp, of_apply, Fin.succ_ne_zero, ↓reduceIte, Fin.succ_inj]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

theorem pivot_mul_apply (i : Fin (a + 1)) (j : Fin (b + 1)) :
    (rowOp S * S * colOp S) i j =
      (rowOp S * S) i 0 * colOp S 0 j + ∑ k : Fin b, (rowOp S * S) i k.succ * colOp S k.succ j := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]

theorem pivot_zero_zero : (rowOp S * S * colOp S) 0 0 = S 0 0 := by
  rw [pivot_mul_apply]; simp [colOp, Fin.succ_ne_zero, rowOp_mul_zero]

theorem pivot_succ_zero (i : Fin a) : (rowOp S * S * colOp S) i.succ 0 = 0 := by
  rw [pivot_mul_apply]; simp [colOp, Fin.succ_ne_zero, rowOp_mul_succ]; ring

theorem pivot_zero_succ (j : Fin b) : (rowOp S * S * colOp S) 0 j.succ = 0 := by
  rw [pivot_mul_apply]
  simp only [colOp, of_apply, Fin.succ_ne_zero, ↓reduceIte, Fin.succ_inj, rowOp_mul_zero]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

theorem pivot_succ_succ (i : Fin a) (j : Fin b) :
    (rowOp S * S * colOp S) i.succ j.succ = S 0 0 * schur S i j := by
  rw [pivot_mul_apply]
  simp only [colOp, of_apply, Fin.succ_ne_zero, ↓reduceIte, Fin.succ_inj, rowOp_mul_succ]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, schur, of_apply]
  ring

theorem pivot_hcol (i : Fin (a + 1)) (hi : i ≠ 0) : (rowOp S * S * colOp S) i 0 = 0 := by
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hi
  exact pivot_succ_zero S i

theorem pivot_hrow (j : Fin (b + 1)) (hj : j ≠ 0) : (rowOp S * S * colOp S) 0 j = 0 := by
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hj
  exact pivot_zero_succ S j

theorem pivot_block :
    (rowOp S * S * colOp S).submatrix Fin.succ Fin.succ = S 0 0 • schur S := by
  ext i j; rw [submatrix_apply, pivot_succ_succ]; rfl

theorem det_rowOp : (rowOp S).det = S 0 0 ^ a := by
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  rw [Finset.sum_eq_zero (fun j _ => by simp [rowOp, Fin.succ_ne_zero]), add_zero]
  have : (rowOp S).submatrix Fin.succ (Fin.succAbove 0) = S 0 0 • (1 : Matrix (Fin a) (Fin a) R) := by
    ext i k
    simp [rowOp, Fin.succ_ne_zero, Matrix.one_apply, Fin.succ_inj]
  rw [this, det_smul, det_one, mul_one, Fintype.card_fin]
  simp [rowOp]

theorem det_colOp : (colOp S).det = S 0 0 ^ b := by
  rw [← det_transpose, det_succ_row_zero, Fin.sum_univ_succ]
  rw [Finset.sum_eq_zero (fun j _ => by simp [colOp, Fin.succ_ne_zero]), add_zero]
  have : (colOp S)ᵀ.submatrix Fin.succ (Fin.succAbove 0) = S 0 0 • (1 : Matrix (Fin b) (Fin b) R) := by
    ext i k
    simp only [Fin.succAbove_zero, submatrix_apply, transpose_apply, colOp, of_apply,
      Fin.succ_ne_zero, ↓reduceIte, Fin.succ_inj, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    split_ifs <;> simp_all [eq_comm]
  rw [this, det_smul, det_one, mul_one, Fintype.card_fin]
  simp [colOp]

theorem adj_pivot_adj :
    adjugate (rowOp S) * (rowOp S * S * colOp S) * adjugate (colOp S) =
      ((rowOp S).det * (colOp S).det) • S := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, adjugate_mul, Matrix.mul_assoc, mul_adjugate,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_comm]

/-- **The pivot step.** For a prime `Q` with `S 0 0 ∉ Q`, the minors of size `t + 1` of `S` lie
in `Q` iff the minors of size `t` of `schur S` do. -/
theorem pivot_iff (t : ℕ) (Q : Ideal R) [hQ : Q.IsPrime] (hu : S 0 0 ∉ Q) :
    minors (t + 1) S ≤ Q ↔ minors t (schur S) ≤ Q := by
  have hupow : ∀ k : ℕ, S 0 0 ^ k ∉ Q := fun k h => hu (hQ.mem_of_pow_mem k h)
  constructor
  · intro h
    rw [minors_le_iff]; intro f g
    have h1 := mul_minor_mem_block t _ (pivot_hrow S) f g
    rw [pivot_block, pivot_zero_zero, minor_smul] at h1
    have h2 := h (minors_mul_le_right (t + 1) (rowOp S) S
      (minors_mul_le_left (t + 1) (rowOp S * S) (colOp S) h1))
    rcases hQ.mem_or_mem h2 with h3 | h3
    · exact absurd h3 hu
    rcases hQ.mem_or_mem h3 with h4 | h4
    · exact absurd h4 (hupow t)
    · exact h4
  · intro h
    have hD : minors (t + 1) (rowOp S * S * colOp S) ≤ Q := by
      refine (minors_succ_le_block t _ (pivot_hcol S) (pivot_hrow S)).trans ?_
      rw [pivot_block]
      exact (minors_smul_le t _ _).trans h
    rw [minors_le_iff]; intro f g
    have h1 := minor_mem (t + 1) (((rowOp S).det * (colOp S).det) • S) f g
    rw [← adj_pivot_adj] at h1
    have h2 := hD (minors_mul_le_right (t + 1) (adjugate (rowOp S)) (rowOp S * S * colOp S)
      (minors_mul_le_left (t + 1) _ (adjugate (colOp S)) h1))
    rw [adj_pivot_adj, minor_smul] at h2
    rcases hQ.mem_or_mem h2 with h3 | h3
    · rw [det_rowOp, det_colOp, ← pow_add, ← pow_mul] at h3
      exact absurd h3 (hupow _)
    · exact h3

theorem pivot_minimalPrimes (t : ℕ) (P : Ideal R) (hP : P ∈ (minors (t + 1) S).minimalPrimes)
    (hu : S 0 0 ∉ P) : P ∈ (minors t (schur S)).minimalPrimes := by
  have hPp : P.IsPrime := hP.1.1
  refine ⟨⟨hPp, (pivot_iff S t P hu).1 hP.1.2⟩, ?_⟩
  rintro q ⟨hq, hle⟩ hqP
  exact hP.2 ⟨hq, (pivot_iff S t q (fun h => hu (hqP h))).2 hle⟩ hqP

end Pivot

theorem schur_transpose {a : ℕ} (S : Matrix (Fin (a + 1)) (Fin (a + 1)) R) (hS : Sᵀ = S) :
    (schur S)ᵀ = schur S := by
  have h : ∀ i j, S j i = S i j := fun i j => by
    have := congrFun (congrFun hS i) j; rwa [transpose_apply] at this
  ext i j
  simp only [transpose_apply, schur, of_apply, h j.succ i.succ, h j.succ 0, h 0 i.succ]
  ring

/-! ### Passing to the polynomial ring -/

section Poly

open Polynomial

variable {a b : ℕ}

/-- The matrix `S` with `X` added at the position `(0, 0)`. -/
noncomputable def addX (S : Matrix (Fin (a + 1)) (Fin (b + 1)) R) :
    Matrix (Fin (a + 1)) (Fin (b + 1)) R[X] :=
  S.map C + Matrix.single 0 0 X

theorem addX_map_eval (S : Matrix (Fin (a + 1)) (Fin (b + 1)) R) :
    (addX S).map (evalRingHom (0 : R)) = S := by
  ext i j
  simp only [addX, Matrix.map_apply, Matrix.add_apply, Matrix.single_apply, coe_evalRingHom]
  split_ifs <;> simp

theorem addX_transpose (S : Matrix (Fin (a + 1)) (Fin (a + 1)) R) (hS : Sᵀ = S) :
    (addX S)ᵀ = addX S := by
  rw [addX, transpose_add, ← transpose_map, hS, transpose_single]

theorem addX_zero_zero_notMem (S : Matrix (Fin (a + 1)) (Fin (b + 1)) R) (P : Ideal R)
    (hP : P.IsPrime) : addX S 0 0 ∉ P.map (C : R →+* R[X]) := by
  intro h
  rw [Ideal.mem_map_C_iff] at h
  have := h 1
  simp only [addX, Matrix.add_apply, Matrix.map_apply, Matrix.single_apply, and_self, ite_true,
    coeff_add, coeff_C, one_ne_zero, ite_false, coeff_X_one, zero_add] at this
  exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr this)

theorem minor_addX_eval (t : ℕ) (S : Matrix (Fin (a + 1)) (Fin (b + 1)) R) (f : Fin t → Fin (a + 1))
    (g : Fin t → Fin (b + 1)) :
    (S.submatrix f g).det = (((addX S).submatrix f g).det).coeff 0 := by
  rw [coeff_zero_eq_eval_zero, ← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, submatrix_apply, submatrix_apply]
  exact (congrFun (congrFun (addX_map_eval S) _) _).symm

theorem minors_addX_le (t : ℕ) (S : Matrix (Fin (a + 1)) (Fin (b + 1)) R) (P : Ideal R)
    (hall : ∀ i j, S i j ∈ P) : minors (t + 2) (addX S) ≤ P.map (C : R →+* R[X]) := by
  rw [minors_le_iff]; intro f g
  rw [← Ideal.mk_ker (I := P), ← Polynomial.ker_mapRingHom, RingHom.mem_ker, RingHom.map_det]
  have h1 : ∀ i j, (mapRingHom (Ideal.Quotient.mk P)) (addX S i j) =
      Matrix.single (0 : Fin (a + 1)) (0 : Fin (b + 1)) X i j := by
    intro i j
    simp only [addX, Matrix.add_apply, Matrix.map_apply, Matrix.single_apply, coe_mapRingHom,
      Polynomial.map_add, map_C, Ideal.Quotient.eq_zero_iff_mem.mpr (hall i j), C_0, zero_add]
    split_ifs <;> simp
  by_cases h01 : f 0 = f 1
  · apply det_zero_of_row_eq (show (0 : Fin (t + 2)) ≠ 1 by simp)
    ext j; simp [RingHom.mapMatrix_apply, h01]
  · obtain ⟨k, hk⟩ : ∃ k, f k ≠ 0 := by
      by_cases h0 : f 0 = 0
      · exact ⟨1, fun h => h01 (h0.trans h.symm)⟩
      · exact ⟨0, h0⟩
    apply det_eq_zero_of_row_eq_zero k
    intro j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, submatrix_apply, h1]
    exact Matrix.single_apply_of_row_ne (Ne.symm hk) _ _ _

/-- **All entries in `P`.** If every entry of `S` lies in the prime ideal `P`, which is minimal
over the minors of size `t + 2`, then `P [X]` is minimal over the minors of size `t + 2` of
`addX S`. -/
theorem map_C_mem_minimalPrimes [IsNoetherianRing R] (t : ℕ)
    (S : Matrix (Fin (a + 1)) (Fin (b + 1)) R) (P : Ideal R)
    (hP : P ∈ (minors (t + 2) S).minimalPrimes) (hall : ∀ i j, S i j ∈ P) :
    P.map (C : R →+* R[X]) ∈ (minors (t + 2) (addX S)).minimalPrimes := by
  classical
  have hPp : P.IsPrime := hP.1.1
  have hle : minors (t + 2) (addX S) ≤ P.map C := minors_addX_le t S P hall
  obtain ⟨Q, hQ, hQle⟩ := Ideal.exists_minimalPrimes_le hle
  suffices Q = P.map C by rw [← this]; exact hQ
  by_contra hne
  have hlt : Q < P.map C := lt_of_le_of_ne hQle hne
  have hQp : Q.IsPrime := hQ.1.1
  let M : Ideal R[X] := P.comap (evalRingHom (0 : R))
  have hMp : M.IsPrime := Ideal.comap_isPrime _ _
  have hPM : P.map C ≤ M := by
    rw [Ideal.map_le_iff_le_comap]; intro x hx
    rw [Ideal.mem_comap, Ideal.mem_comap, coe_evalRingHom, eval_C]; exact hx
  have hXM : (X : R[X]) ∈ M := by
    rw [Ideal.mem_comap, coe_evalRingHom, eval_X]; exact P.zero_mem
  have hMC : M.comap C = P := by
    ext x; rw [Ideal.mem_comap, Ideal.mem_comap, coe_evalRingHom, eval_C]
  have hMmin : M ∈ (Q ⊔ Ideal.span {(X : R[X])}).minimalPrimes := by
    refine ⟨⟨hMp, sup_le (hQle.trans hPM) ?_⟩, ?_⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff]; exact hXM
    · rintro Q' ⟨hQ'p, hQ'⟩ hQ'M
      have hX : (X : R[X]) ∈ Q' := hQ' (Ideal.mem_sup_right (Ideal.subset_span rfl))
      have h1 : minors (t + 2) S ≤ Q'.comap C := by
        rw [minors_le_iff]; intro f g
        rw [Ideal.mem_comap]
        set y := ((addX S).submatrix f g).det
        have e1 : C (S.submatrix f g).det = y - (y - C (S.submatrix f g).det) := by ring
        rw [e1]
        refine Q'.sub_mem (hQ' (Ideal.mem_sup_left (hQ.1.2 (minor_mem _ _ f g)))) ?_
        rw [minor_addX_eval]
        obtain ⟨g', hg⟩ := X_dvd_sub_C (p := y)
        rw [hg]; exact Q'.mul_mem_right g' hX
      have h2 : Q'.comap C ≤ P := by rw [← hMC]; exact Ideal.comap_mono hQ'M
      have h3 : P ≤ Q'.comap C := hP.2 ⟨Ideal.comap_isPrime _ _, h1⟩ h2
      intro x hx
      rw [← X_mul_divX_add x]
      refine Q'.add_mem (Q'.mul_mem_right _ hX) ?_
      have : x.coeff 0 ∈ P := by rw [coeff_zero_eq_eval_zero]; exact hx
      exact h3 this
  have hK := Ideal.map_height_le_one_of_mem_minimalPrimes hMmin
  let π := Ideal.Quotient.mk Q
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hker : RingHom.ker π = Q := Ideal.mk_ker
  have hA : ((P.map C).map π).IsPrime :=
    Ideal.map_isPrime_of_surjective hπ (by rw [hker]; exact hQle)
  have hB : (M.map π).IsPrime :=
    Ideal.map_isPrime_of_surjective hπ (by rw [hker]; exact hQle.trans hPM)
  have h1 : (⊥ : Ideal (R[X] ⧸ Q)) < (P.map C).map π := by
    rw [bot_lt_iff_ne_bot]
    intro h
    obtain ⟨f, hfP, hfQ⟩ := IsConcreteLE.exists_of_lt hlt
    have : π f ∈ (P.map C).map π := Ideal.mem_map_of_mem _ hfP
    rw [h, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
    exact hfQ this
  have h2 : (P.map C).map π < M.map π := by
    refine lt_of_le_of_ne (Ideal.map_mono hPM) fun heq => ?_
    have : π X ∈ (P.map C).map π := by rw [heq]; exact Ideal.mem_map_of_mem _ hXM
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ hπ, ← RingHom.ker_eq_comap_bot, hker,
      sup_eq_left.mpr hQle, Ideal.mem_map_C_iff] at this
    have := this 1
    rw [coeff_X_one] at this
    exact hPp.ne_top ((Ideal.eq_top_iff_one P).mpr this)
  have hbot : (⊥ : Ideal (R[X] ⧸ Q)).IsPrime := Ideal.isPrime_bot
  have h3 := Ideal.height_add_one_le_of_lt_of_isPrime h1
  have h4 := Ideal.height_add_one_le_of_lt_of_isPrime h2
  have h5 : (2 : ℕ∞) ≤ (M.map π).height := by
    calc (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
      _ ≤ (⊥ : Ideal (R[X] ⧸ Q)).height + 1 + 1 := by gcongr; exact zero_le
      _ ≤ ((P.map C).map π).height + 1 := by gcongr
      _ ≤ _ := h4
  have := h5.trans hK
  norm_num at this

end Poly

/-! ### The induction -/

section Induction

universe u

open Polynomial

/-- Eagon–Northcott for the minors of size `t + 1`. -/
def ENBound (t : ℕ) : Prop :=
  ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] (a b : ℕ) (A : Matrix (Fin a) (Fin b) R)
    (P : Ideal R), P ∈ (minors (t + 1) A).minimalPrimes → P.height ≤ ((a - t) * (b - t) : ℕ)

/-- Kutz for the minors of size `t + 1`. -/
def KZBound (t : ℕ) : Prop :=
  ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] (a : ℕ) (A : Matrix (Fin a) (Fin a) R),
    Aᵀ = A → ∀ P : Ideal R, P ∈ (minors (t + 1) A).minimalPrimes → (2 : R) ∉ P →
      P.height ≤ ((a - t + 1).choose 2 : ℕ)

theorem height_le_of_mem_minimalPrimes_bot {R : Type u} [CommRing R] [IsNoetherianRing R]
    {P : Ideal R} (hP : P ∈ (⊥ : Ideal R).minimalPrimes) (k : ℕ) : P.height ≤ k := by
  have h : (⊥ : Ideal R) = Ideal.span ((∅ : Finset R) : Set R) := by simp
  rw [h] at hP
  refine (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hP).trans ?_
  simp

theorem minors_rows_empty {n : Type*} (t : ℕ) (A : Matrix (Fin 0) n R) : minors (t + 1) A = ⊥ := by
  rw [eq_bot_iff, minors_le_iff]; intro f g; exact (f 0).elim0

theorem minors_cols_empty {m : Type*} (t : ℕ) (A : Matrix m (Fin 0) R) : minors (t + 1) A = ⊥ := by
  rw [eq_bot_iff, minors_le_iff]; intro f g; exact (g 0).elim0

theorem en_zero : ENBound.{u} 0 := by
  intro R _ _ a b A P hP
  classical
  have h : minors 1 A = Ideal.span
      ((Finset.univ.image fun p : Fin a × Fin b => A p.1 p.2 : Finset R) : Set R) := by
    rw [minors_one, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rw [h] at hP
  refine (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hP).trans ?_
  have := Finset.card_image_le (s := (Finset.univ : Finset (Fin a × Fin b)))
    (f := fun p => A p.1 p.2)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at this
  rw [Nat.sub_zero, Nat.sub_zero]
  exact_mod_cast this

theorem en_succ {t : ℕ} (ih : ENBound.{u} t) : ENBound.{u} (t + 1) := by
  have key : ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] (a b : ℕ)
      (A : Matrix (Fin (a + 1)) (Fin (b + 1)) R) (P : Ideal R),
      P ∈ (minors (t + 1 + 1) A).minimalPrimes → A 0 0 ∉ P →
      P.height ≤ ((a + 1 - (t + 1)) * (b + 1 - (t + 1)) : ℕ) := by
    intro R _ _ a b A P hP hu
    have := ih R a b (schur A) P (pivot_minimalPrimes A (t + 1) P hP hu)
    simpa [Nat.add_sub_add_right] using this
  intro R _ _ a b A P hP
  classical
  have hPp : P.IsPrime := hP.1.1
  rcases a with _ | a
  · rw [minors_rows_empty] at hP; exact height_le_of_mem_minimalPrimes_bot hP _
  rcases b with _ | b
  · rw [minors_cols_empty] at hP; exact height_le_of_mem_minimalPrimes_bot hP _
  by_cases hex : ∃ i j, A i j ∉ P
  · obtain ⟨i, j, hij⟩ := hex
    refine key R a b (A.submatrix (Equiv.swap 0 i) (Equiv.swap 0 j)) P ?_ ?_
    · rwa [minors_reindex]
    · simpa [Equiv.swap_apply_left] using hij
  push Not at hex
  have hmin := map_C_mem_minimalPrimes t A P hP hex
  have := key R[X] a b (addX A) (P.map C) hmin (addX_zero_zero_notMem A P hPp)
  exact (height_le_height_map_C P).trans this

theorem en_all (t : ℕ) : ENBound.{u} t := by
  induction t with
  | zero => exact en_zero
  | succ t ih => exact en_succ ih

theorem kz_zero : KZBound.{u} 0 := by
  intro R _ _ a A hA P hP _
  classical
  have hs : ∀ i j, A i j = A j i := fun i j => by
    have := congrFun (congrFun hA j) i; rwa [transpose_apply] at this
  let F : Sym2 (Fin a) → R := Sym2.lift ⟨fun i j => A i j, hs⟩
  have h : minors 1 A = Ideal.span ((Finset.univ.image F : Finset R) : Set R) := by
    rw [minors_one, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    apply le_antisymm
    · rw [Ideal.span_le, Set.range_subset_iff]; intro p
      exact Ideal.subset_span ⟨s(p.1, p.2), rfl⟩
    · rw [Ideal.span_le, Set.range_subset_iff]; intro x
      induction x using Sym2.ind with
      | h i j => exact Ideal.subset_span ⟨(i, j), rfl⟩
  rw [h] at hP
  refine (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hP).trans ?_
  have := Finset.card_image_le (s := (Finset.univ : Finset (Sym2 (Fin a)))) (f := F)
  rw [Finset.card_univ, Sym2.card, Fintype.card_fin] at this
  rw [Nat.sub_zero]
  exact_mod_cast this

theorem kz_succ {t : ℕ} (ih : KZBound.{u} t) : KZBound.{u} (t + 1) := by
  have key : ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] (a : ℕ)
      (A : Matrix (Fin (a + 1)) (Fin (a + 1)) R), Aᵀ = A → ∀ (P : Ideal R),
      P ∈ (minors (t + 1 + 1) A).minimalPrimes → (2 : R) ∉ P → (∃ i, A i i ∉ P) →
      P.height ≤ ((a + 1 - (t + 1) + 1).choose 2 : ℕ) := by
    intro R _ _ a A hA P hP h2 ⟨i, hi⟩
    set A' := A.submatrix (Equiv.swap 0 i) (Equiv.swap 0 i)
    have hA' : A'ᵀ = A' := by rw [transpose_submatrix, hA]
    have hP' : P ∈ (minors (t + 1 + 1) A').minimalPrimes := by rwa [minors_reindex]
    have hu : A' 0 0 ∉ P := by simpa [A', Equiv.swap_apply_left] using hi
    have := ih R a (schur A') (schur_transpose A' hA') P (pivot_minimalPrimes A' (t + 1) P hP' hu) h2
    simpa [Nat.add_sub_add_right] using this
  intro R _ _ a A hA P hP h2
  classical
  have hPp : P.IsPrime := hP.1.1
  rcases a with _ | a
  · rw [minors_rows_empty] at hP; exact height_le_of_mem_minimalPrimes_bot hP _
  by_cases hdiag : ∃ i, A i i ∉ P
  · exact key R a A hA P hP h2 hdiag
  push Not at hdiag
  by_cases hoff : ∃ i j, A i j ∉ P
  · obtain ⟨i, j, hij⟩ := hoff
    have hne : j ≠ i := fun h => hij (h ▸ hdiag i)
    set E := transvection j i (1 : R) with hE
    have hET : Eᵀ = transvection i j 1 := by
      rw [hE, transvection, transvection, transpose_add, transpose_one, transpose_single]
    have hdet : IsUnit E.det := by rw [hE, det_transvection_of_ne _ _ hne]; exact isUnit_one
    have hdetT : IsUnit Eᵀ.det := by rw [det_transpose]; exact hdet
    have hJ : minors (t + 1 + 1) (Eᵀ * A * E) = minors (t + 1 + 1) A := by
      rw [minors_mul_right_eq _ _ _ hdet, minors_mul_left_eq _ _ _ hdetT]
    have hsym' : (Eᵀ * A * E)ᵀ = Eᵀ * A * E := by
      rw [transpose_mul, transpose_mul, transpose_transpose, hA, Matrix.mul_assoc]
    refine key R a (Eᵀ * A * E) hsym' P (by rwa [hJ]) h2 ⟨i, ?_⟩
    rw [Matrix.mul_assoc, hET, transvection_mul_apply_same, hE, mul_transvection_apply_same,
      mul_transvection_apply_same, one_mul, one_mul, one_mul]
    have hji : A j i = A i j := by
      have := congrFun (congrFun hA i) j
      rwa [transpose_apply] at this
    rw [hji]
    intro h
    rw [add_assoc] at h
    have h' := (Ideal.add_mem_iff_right _ (hdiag i)).mp h
    rw [← add_assoc] at h'
    have h'' := (Ideal.add_mem_iff_left _ (hdiag j)).mp h'
    rw [← two_mul] at h''
    rcases hPp.mem_or_mem h'' with h2P | h2P
    · exact h2 h2P
    · exact hij h2P
  push Not at hoff
  have hmin := map_C_mem_minimalPrimes t A P hP hoff
  have h2' : (2 : R[X]) ∉ P.map C := by
    intro h
    rw [← map_ofNat (C : R →+* R[X]) 2, ← Ideal.mem_comap, comap_map_C] at h
    exact h2 h
  have := key R[X] a (addX A) (addX_transpose A hA) (P.map C) hmin h2'
    ⟨0, addX_zero_zero_notMem A P hPp⟩
  exact (height_le_height_map_C P).trans this

theorem kz_all (t : ℕ) : KZBound.{u} t := by
  induction t with
  | zero => exact kz_zero
  | succ t ih => exact kz_succ ih

/-- **Eagon–Northcott (1962).** Over a Noetherian ring, every prime ideal minimal over the
minors of size `t ≥ 1` of an `a × b` matrix has height at most `(a - t + 1) * (b - t + 1)`. -/
theorem eagon_northcott {R : Type u} [CommRing R] [IsNoetherianRing R] {a b t : ℕ} (ht : 1 ≤ t)
    (A : Matrix (Fin a) (Fin b) R) (P : Ideal R) (hP : P ∈ (minors t A).minimalPrimes) :
    P.height ≤ ((a - t + 1) * (b - t + 1) : ℕ) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  refine (en_all s R a b A P hP).trans ?_
  exact_mod_cast Nat.mul_le_mul (by omega) (by omega)

/-- **Kutz (1974).** Over a Noetherian ring, every prime ideal `P` with `2 ∉ P` that is minimal
over the minors of size `t ≥ 1` of a symmetric `a × a` matrix has height at most
`(a - t + 2).choose 2`. -/
theorem kutz {R : Type u} [CommRing R] [IsNoetherianRing R] {a t : ℕ} (ht : 1 ≤ t)
    (A : Matrix (Fin a) (Fin a) R) (hA : Aᵀ = A) (P : Ideal R)
    (hP : P ∈ (minors t A).minimalPrimes) (h2 : (2 : R) ∉ P) :
    P.height ≤ ((a - t + 2).choose 2 : ℕ) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  refine (kz_all s R a A hA P hP h2).trans ?_
  exact_mod_cast Nat.choose_le_choose 2 (by omega)

end Induction


end Determinantal
