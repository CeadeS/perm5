/-
The polynomial `F_{r,5} = ∑ i, ∏ j, x i j` (`r` blocks of `5` variables) and its expansion
along a line.
-/
import PermN.Basic

open Matrix Finset Polynomial

namespace Chow

variable {F : Type*} [Field F] {r : ℕ}

/-- The universal polynomial for Chow decompositions: `r` monomials of degree `5` in
disjoint sets of variables. -/
def chow5 (X : Fin r → Fin 5 → F) : F := ∑ i, ∏ j, X i j

theorem chow5_smul (t : F) (X : Fin r → Fin 5 → F) : chow5 (t • X) = t ^ 5 * chow5 X := by
  simp only [chow5, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.mul_sum]

theorem chow5_zero : chow5 (0 : Fin r → Fin 5 → F) = 0 := by
  simp [chow5]

/-- The polynomial `lam ↦ chow5 (p + lam • y)`. -/
noncomputable def lineP (p y : Fin r → Fin 5 → F) : F[X] :=
  ∑ i, ∏ j, (C (p i j) + X * C (y i j))

theorem lineP_eval (p y : Fin r → Fin 5 → F) (lam : F) :
    (lineP p y).eval lam = chow5 (p + lam • y) := by
  simp only [lineP, chow5, eval_finsetSum, eval_prod, eval_add, eval_mul, eval_C, eval_X,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- Coefficients of a polynomial that is divisible by `X ^ 2` as a function. -/
theorem poly_coeffs [Infinite F] (P : F[X]) (q c g t : F)
    (h : ∀ lam : F, P.eval lam = lam ^ 2 * (q + lam * c + lam ^ 2 * g + lam ^ 3 * t)) :
    P.coeff 1 = 0 ∧ P.coeff 2 = q ∧ P.coeff 3 = c := by
  have hP : P = C q * X ^ 2 + C c * X ^ 3 + C g * X ^ 4 + C t * X ^ 5 := by
    apply Polynomial.funext
    intro lam
    rw [h]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    ring
  rw [hP]
  simp [coeff_C_mul, coeff_X_pow]

/-- The factor of one block, when the base point vanishes at the variables in `Zs`. -/
theorem block_coeff (Zs : Finset (Fin 5)) (p v : Fin 5 → F) (hp : ∀ j ∈ Zs, p j = 0) (n : ℕ) :
    (∏ j, (C (p j) + X * C (v j))).coeff n
      = if Zs.card ≤ n then (∏ j ∈ Zs, v j)
          * (∏ j ∈ Zsᶜ, (C (p j) + X * C (v j))).coeff (n - Zs.card) else 0 := by
  rw [← Finset.prod_mul_prod_compl Zs]
  have h1 : ∏ j ∈ Zs, (C (p j) + X * C (v j)) = X ^ Zs.card * C (∏ j ∈ Zs, v j) := by
    rw [map_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j hj => by rw [hp j hj, C_0, zero_add]
  rw [h1, mul_assoc, coeff_X_pow_mul', coeff_C_mul]

theorem block_coeff_zero (s : Finset (Fin 5)) (p v : Fin 5 → F) :
    (∏ j ∈ s, (C (p j) + X * C (v j))).coeff 0 = ∏ j ∈ s, p j := by
  rw [coeff_zero_eq_eval_zero, eval_prod]
  simp

end Chow
