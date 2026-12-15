/-
The hafnian of order 14: lower bounds for regular determinantal representations, for
algebraic branching programs and for symmetric regular determinantal representations.
-/
import Hafnian.Shift

open Matrix PermN

namespace Hafnian

variable {F : Type*} [Field F]

/-- **Main theorem for the hafnian of order 14.** Let `F` be an infinite field with `2 ≠ 0`.
If `det (A₀ + A₁ X) = haf₁₄ X` with `rank A₀ = m - 1`, then `m ≥ 49`. -/
theorem rdc_haf14_ge_49 [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : (Edge 14 → F) →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hdet : ∀ X, (A₀ + A₁ X).det = haf 7 X) (hreg : A₀.rank + 1 = m) : 49 ≤ m :=
  rdc_haf14_ge_49_of eg14 h2 A₀ A₁ hdet hreg

/-- The same for `det (A₀ + A₁ X) = c * haf₁₄ X` with `c ≠ 0`. -/
theorem rdc_haf14_ge_49_scaled [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : (Edge 14 → F) →ₗ[F] Matrix (Fin m) (Fin m) F)
    (c : F) (hc : c ≠ 0)
    (hdet : ∀ X, (A₀ + A₁ X).det = c * haf 7 X) (hreg : A₀.rank + 1 = m) : 49 ≤ m :=
  rdc_haf14_ge_49_scaled_of eg14 h2 A₀ A₁ c hc hdet hreg

/-- **Branching programs.** Every algebraic branching program that computes the hafnian of
order 14 has at least `50` vertices. -/
theorem abp_haf14_ge_50 [Infinite F] (h2 : (2 : F) ≠ 0) {s : ℕ} (hs : 2 ≤ s)
    (P : ABP (Edge 14 → F) F s) (heval : ∀ X, P.eval hs X = haf 7 X) : 50 ≤ s :=
  abp_haf14_ge_50_of eg14 h2 hs P heval

/-- **Symmetric representations.** A regular determinantal representation of the hafnian of
order 14 by symmetric matrices has size at least `97`. -/
theorem rsdc_haf14_ge_97 [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : (Edge 14 → F) →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ X, (A₁ X)ᵀ = A₁ X)
    (hdet : ∀ X, (A₀ + A₁ X).det = haf 7 X) (hreg : A₀.rank + 1 = m) : 97 ≤ m :=
  rsdc_haf14_ge_97_of eg14 h2 A₀ A₁ hsym₀ hsym₁ hdet hreg

end Hafnian
