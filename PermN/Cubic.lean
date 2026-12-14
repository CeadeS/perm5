/-
The cubic coefficient `c3 z y = [λ³] perm (z + λ y)` and its basic properties,
and elementary facts about small permanents.
-/
import PermN.Basic

open Matrix Polynomial

namespace PermN

variable {n : ℕ} {R : Type*} [CommRing R]

theorem map_permanent {S : Type*} [CommRing S] (φ : R →+* S) (M : Mn n R) :
    φ M.permanent = (M.map φ).permanent := by
  simp [permanent, map_sum, map_prod]

/-- The polynomial `λ ↦ perm (z + λ y)`. -/
noncomputable def linePoly (z y : Mn n R) : R[X] :=
  (Matrix.of fun i j => C (z i j) + X * C (y i j) : Mn n R[X]).permanent

/-- The coefficient of `λ³` in `perm (z + λ y)`. -/
noncomputable def c3 (z y : Mn n R) : R := (linePoly z y).coeff 3

theorem linePoly_eval (z y : Mn n R) (lam : R) :
    (linePoly z y).eval lam = (z + lam • y).permanent := by
  rw [linePoly, ← coe_evalRingHom, map_permanent]
  congr 1
  ext i j
  simp <;> ring

theorem linePoly_map {S : Type*} [CommRing S] (φ : R →+* S) (z y : Mn n R) :
    (linePoly z y).map φ = linePoly (z.map φ) (y.map φ) := by
  rw [linePoly, ← coe_mapRingHom, map_permanent]
  congr 1
  ext i j
  simp

theorem c3_map {S : Type*} [CommRing S] (φ : R →+* S) (z y : Mn n R) :
    φ (c3 z y) = c3 (z.map φ) (y.map φ) := by
  rw [c3, c3, ← linePoly_map, coeff_map]

theorem linePoly_τ (t : R) (z y : Mn n R) :
    linePoly (τ t z) (τ t y) = C (t ^ Wn n) * linePoly z y := by
  have h := hom_permanent (R := R[X]) (n := n) (C t)
    (Matrix.of fun i j => C (z i j) + X * C (y i j))
  simp only [pow_zero, one_mul] at h
  rw [linePoly, linePoly, map_pow, ← h]
  congr 1
  ext i j
  simp only [τ_apply, Matrix.of_apply, map_mul, map_pow]
  ring

theorem c3_τ (t : R) (z y : Mn n R) : c3 (τ t z) (τ t y) = t ^ Wn n * c3 z y := by
  rw [c3, linePoly_τ, coeff_C_mul, c3]

theorem c3_submatrix (ρ γ : Equiv.Perm (Fin n)) (z y : Mn n R) :
    c3 (z.submatrix ρ γ) (y.submatrix ρ γ) = c3 z y := by
  have : linePoly (z.submatrix ρ γ) (y.submatrix ρ γ) = linePoly z y := by
    have e : (Matrix.of fun i j => C (z.submatrix ρ γ i j) + X * C (y.submatrix ρ γ i j) :
        Mn n R[X]) = (Matrix.of fun i j => C (z i j) + X * C (y i j) : Mn n R[X]).submatrix ρ γ := by
      ext i j
      simp
    rw [linePoly, e, permanent_submatrix, linePoly]
  rw [c3, this, c3]

/-- Substituting polynomial curves into `c3` gives a polynomial. -/
theorem c3_eval (Zp Yp : Cell n → R[X]) (t : R) :
    (c3 (Matrix.of fun i j => Zp (i, j)) (Matrix.of fun i j => Yp (i, j))).eval t
      = c3 (Matrix.of fun i j => (Zp (i, j)).eval t) (Matrix.of fun i j => (Yp (i, j)).eval t) := by
  rw [← coe_evalRingHom, c3_map]
  rfl

/-- Identification of `c3` from an expansion along a line. -/
theorem c3_eq_of_line {F : Type*} [Field F] [Infinite F] (z y : Mn n F) (g0 g1 g2 g3 g4 : F)
    (h : ∀ lam : F, (z + lam • y).permanent
      = lam ^ 2 * (g0 + lam * g1 + lam ^ 2 * g2 + lam ^ 3 * g3 + lam ^ 4 * g4)) :
    c3 z y = g1 := by
  have hp : linePoly z y
      = C g0 * X ^ 2 + C g1 * X ^ 3 + C g2 * X ^ 4 + C g3 * X ^ 5 + C g4 * X ^ 6 := by
    apply Polynomial.funext
    intro lam
    rw [linePoly_eval, h]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    ring
  rw [c3, hp]
  simp [coeff_C_mul, coeff_X_pow]

/-- A linear functional on matrices is determined by its values on elementary matrices. -/
theorem lin_eq_sum (L : Mn n R →ₗ[R] R) (M : Mn n R) :
    L M = ∑ i, ∑ j, M i j * L (E (i, j)) := by
  have hM : M = ∑ i, ∑ j, M i j • (E (i, j) : Mn n R) := by
    conv_lhs => rw [matrix_eq_sum_single M]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [E, Matrix.smul_single]
  conv_lhs => rw [hM]
  simp [map_sum]

/-- If the first row is `e₀`, the permanent is the permanent of the complementary minor. -/
theorem permanent_row_zero {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) R)
    (h : ∀ j, M 0 j = if j = 0 then 1 else 0) :
    M.permanent = (M.submatrix Fin.succ Fin.succ).permanent := by
  rw [← permanent_transpose, permanent_succ, Fintype.sum_eq_single 0]
  · rw [← permanent_transpose (M.submatrix Fin.succ Fin.succ)]
    simp [h]
    rfl
  · intro p hp
    simp [h, hp]

theorem permanent_fin_three (M : Matrix (Fin 3) (Fin 3) R) :
    M.permanent = M 0 0 * M 1 1 * M 2 2 + M 0 0 * M 1 2 * M 2 1 + M 0 1 * M 1 0 * M 2 2
      + M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 + M 0 2 * M 1 1 * M 2 0 := by
  simp [permanent_succ, Fin.sum_univ_succ, Equiv.swap_apply_def]
  ring

/-- The `3 × 3` permanent does not vanish on a hyperplane (or on the whole space). -/
theorem exists_perm3_ne {F : Type*} [Field F] (α : Fin 3 → Fin 3 → F) :
    ∃ Y : Matrix (Fin 3) (Fin 3) F, ∑ a, ∑ b, α a b * Y a b = 0 ∧ Y.permanent ≠ 0 := by
  by_cases h : ∀ a b, α a b = 0
  · exact ⟨1, by simp [h], by rw [permanent_one]; exact one_ne_zero⟩
  · push Not at h
    obtain ⟨i0, j0, hα⟩ := h
    have key : ∀ (c : Fin 3), i0 + c ≠ j0 → c ≠ 0 →
        ∃ Y : Matrix (Fin 3) (Fin 3) F, ∑ a, ∑ b, α a b * Y a b = 0 ∧ Y.permanent ≠ 0 := by
      intro c hc hc0
      refine ⟨Matrix.of fun a b => (if b = a + c then (1 : F) else 0)
        - (if a = i0 ∧ b = j0 then (∑ a, α a (a + c)) / α i0 j0 else 0), ?_, ?_⟩
      · simp only [Matrix.of_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
        have : ∑ a, ∑ b, (if a = i0 ∧ b = j0 then α a b * ((∑ a, α a (a + c)) / α i0 j0) else 0)
            = α i0 j0 * ((∑ a, α a (a + c)) / α i0 j0) := by
          rw [Finset.sum_eq_single i0, Finset.sum_eq_single j0]
          · simp
          · intro b _ hb; simp [hb]
          · simp
          · intro a _ ha; simp [ha]
          · simp
        rw [this]
        field_simp
        ring
      · rw [permanent_fin_three]
        revert hc hc0 hα
        generalize (∑ a, α a (a + c)) / α i0 j0 = x
        fin_cases i0 <;> fin_cases j0 <;> fin_cases c <;> simp
    by_cases h1 : i0 + 1 = j0
    · exact key 2 (by rw [← h1]; intro h2; exact absurd (add_left_cancel h2) (by decide)) (by decide)
    · exact key 1 h1 (by decide)

end PermN
