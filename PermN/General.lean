/-
Degree-independent versions of the line expansion, the vanishing of `b D(z)ᵏ c`, the
identification of gradient, Hessian and cubic coefficient, and the pointwise cubic identity.
Also the Krylov inequality for degree 7.
-/
import PermN.Hyperbolic
import PermN.Cubic

open Matrix Module Polynomial

set_option linter.unusedSectionVars false

noncomputable section

namespace PermN

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The first-order term of `(A + λ B)ᵏ` -/

/-- `S1 A B k = ∑_{i+j=k-1} Aⁱ B Aʲ`. -/
def S1 (A B : Matrix ι ι F) : ℕ → Matrix ι ι F
  | 0 => 0
  | k + 1 => S1 A B k * A + A ^ k * B

theorem S1_add_right (A B B' : Matrix ι ι F) (k : ℕ) :
    S1 A (B + B') k = S1 A B k + S1 A B' k := by
  induction k with
  | zero => simp [S1]
  | succ k ih =>
    simp only [S1, ih, add_mul, mul_add]
    abel

theorem S1_smul_right (A B : Matrix ι ι F) (s : F) (k : ℕ) :
    S1 A (s • B) k = s • S1 A B k := by
  induction k with
  | zero => simp [S1]
  | succ k ih =>
    simp only [S1, ih, smul_mul_assoc, mul_smul_comm, smul_add]

theorem S1_neg_right (A B : Matrix ι ι F) (k : ℕ) : S1 A (-B) k = -S1 A B k := by
  have := S1_smul_right A B (-1) k
  simpa using this

theorem S1_sandwich (A B : Matrix ι ι F) (k : ℕ) :
    S1 A B (k + 1) * A + A * S1 A B (k + 1) = S1 A B (k + 2) + A * S1 A B k * A := by
  simp only [S1, mul_add, add_mul, pow_succ', Matrix.mul_assoc]
  abel

/-- The expansion `(A + λB)ᵏ = Aᵏ + λ S1 + λ² R(λ)` with a polynomial matrix `R`. -/
theorem pow_line (A B : Matrix ι ι F) (k : ℕ) :
    ∃ R : Matrix ι ι F[X], ∀ lam : F, (A + lam • B) ^ k
      = A ^ k + lam • S1 A B k + lam ^ 2 • R.map (eval lam) := by
  induction k with
  | zero => exact ⟨0, fun lam => by simp [S1]⟩
  | succ k ih =>
    obtain ⟨R, hR⟩ := ih
    refine ⟨(S1 A B k * B).map C + R * A.map C + (X : F[X]) • (R * B.map C), fun lam => ?_⟩
    have e1 : ((S1 A B k * B).map C + R * A.map C + (X : F[X]) • (R * B.map C)).map (eval lam)
        = S1 A B k * B + R.map (eval lam) * A + lam • (R.map (eval lam) * B) := by
      ext i j
      simp [Matrix.mul_apply, eval_finsetSum]
    rw [pow_succ, hR lam, e1]
    simp only [S1, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, pow_succ]
    module

/-- The scalar version of `pow_line`. -/
theorem tri_pow_line (A B : Matrix ι ι F) (β γ : ι → F) (k : ℕ) :
    ∃ R : F[X], ∀ lam : F, tri β ((A + lam • B) ^ k) γ
      = tri β (A ^ k) γ + lam * tri β (S1 A B k) γ + lam ^ 2 * R.eval lam := by
  obtain ⟨R, hR⟩ := pow_line A B k
  refine ⟨∑ i, ∑ j, C (β i) * R i j * C (γ j), fun lam => ?_⟩
  rw [hR lam, tri_add_mid, tri_add_mid, tri_smul_mid, tri_smul_mid]
  congr 2
  simp only [tri, dotProduct, mulVec, Matrix.map_apply, eval_finsetSum, eval_mul, eval_C,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ### Comparison of coefficients -/

theorem coeffs_zero [Infinite F] (g0 g1 : F) (R : F[X])
    (h : ∀ lam : F, lam ^ 2 * (g0 + lam * g1 + lam ^ 2 * R.eval lam) = 0) :
    g0 = 0 ∧ g1 = 0 := by
  set p : F[X] := C g0 + X * C g1 + X ^ 2 * R with hp
  have h0 : X ^ 2 * p = 0 := by
    apply Polynomial.funext
    intro x
    simp only [hp, eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_zero]
    exact h x
  have hp0 : p = 0 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ X_ne_zero)
  have e0 := congrArg (fun q : F[X] => q.coeff 0) hp0
  have e1 := congrArg (fun q : F[X] => q.coeff 1) hp0
  simp [hp, coeff_X_pow_mul', coeff_C] at e0 e1
  exact ⟨e0, e1⟩

theorem coeffs_low [Infinite F] (c0 c1 c2 g0 g1 : F) (R : F[X])
    (h : ∀ x : F, c0 + c1 * x + c2 * x ^ 2
      = x ^ 2 * (g0 + x * g1 + x ^ 2 * R.eval x)) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = g0 := by
  set p : F[X] := C c0 + C c1 * X + C c2 * X ^ 2 - C g0 * X ^ 2 - X ^ 3 * C g1 - X ^ 4 * R with hp
  have hp0 : p = 0 := by
    apply Polynomial.funext
    intro x
    simp only [hp, eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_zero]
    linear_combination h x
  have e0 := congrArg (fun q : F[X] => q.coeff 0) hp0
  have e1 := congrArg (fun q : F[X] => q.coeff 1) hp0
  have e2 := congrArg (fun q : F[X] => q.coeff 2) hp0
  simp [hp, coeff_X_pow_mul', coeff_C, coeff_X, coeff_X_pow, coeff_C_mul] at e0 e1 e2
  exact ⟨e0, e1, sub_eq_zero.mp e2⟩

/-- Identification of `c3` from an expansion along a line, in any degree. -/
theorem c3_eq_of_poly {n : ℕ} [Infinite F] (z y : Mn n F) (g0 g1 : F) (R : F[X])
    (h : ∀ lam : F, (z + lam • y).permanent
      = lam ^ 2 * (g0 + lam * g1 + lam ^ 2 * R.eval lam)) :
    c3 z y = g1 := by
  have hp : linePoly z y = X ^ 2 * (C g0 + X * C g1 + X ^ 2 * R) := by
    apply Polynomial.funext
    intro lam
    rw [linePoly_eval, h]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  rw [c3, hp]
  have : X ^ 2 * (C g0 + X * C g1 + X ^ 2 * R) = C g0 * X ^ 2 + C g1 * X ^ 3 + X ^ 4 * R := by
    ring
  rw [this]
  simp [coeff_X_pow_mul', coeff_C_mul, coeff_X_pow]

/-! ### Lines through a point of the endpoint kernel -/

section Line

variable {V : Type*} [AddCommGroup V] [Module F V]
  (b c : V →ₗ[F] (ι → F)) (D : V →ₗ[F] Matrix ι ι F)
  {z : V} (hbz : b z = 0) (hcz : c z = 0)

include hbz hcz in
theorem line_expand (k : ℕ) (y : V) :
    ∃ R : F[X], ∀ lam : F, tri (b (z + lam • y)) (D (z + lam • y) ^ k) (c (z + lam • y))
      = lam ^ 2 * (tri (b y) (D z ^ k) (c y) + lam * tri (b y) (S1 (D z) (D y) k) (c y)
        + lam ^ 2 * R.eval lam) := by
  obtain ⟨R, hR⟩ := tri_pow_line (D z) (D y) (b y) (c y) k
  refine ⟨R, fun lam => ?_⟩
  simp only [map_add, map_smul, hbz, hcz, zero_add, tri_smul_left, tri_smul_right, hR lam]
  ring

variable {r : ℕ} (hlow : ∀ k, k ≤ r → ∀ y, tri (b y) (D y ^ k) (c y) = 0)

include hbz hcz hlow in
theorem q_gen [Infinite F] (k : ℕ) (hk : k ≤ r) (y : V) :
    tri (b y) (D z ^ k) (c y) = 0 ∧ tri (b y) (S1 (D z) (D y) k) (c y) = 0 := by
  obtain ⟨R, hR⟩ := line_expand b c D hbz hcz k y
  exact coeffs_zero _ _ R (fun lam => by rw [← hR lam]; exact hlow k hk _)

include hbz hcz hlow in
theorem pol_gen [Infinite F] (k : ℕ) (hk : k ≤ r) (y y' : V) :
    tri (b y) (D z ^ k) (c y') + tri (b y') (D z ^ k) (c y) = 0 := by
  have h := (q_gen b c D hbz hcz hlow k hk (y + y')).1
  have h1 := (q_gen b c D hbz hcz hlow k hk y).1
  have h2 := (q_gen b c D hbz hcz hlow k hk y').1
  simp only [map_add, tri_add_left, tri_add_right] at h
  linear_combination h - h1 - h2

include hbz hcz hlow in
/-- **Pointwise cubic identity in any degree.** -/
theorem pointwise_cubic_gen [Infinite F] (m : ℕ) (hr : r = m + 2) (h2 : (2 : F) ≠ 0)
    {y w : V} (hbw : b w = b y ᵥ* D z) (hcw : c w = D z *ᵥ c y) :
    tri (b y) (S1 (D z) (D y) (m + 3)) (c y) = 0 := by
  have Γ : ∀ k, k ≤ m + 2 → ∀ u, tri (b u) (S1 (D z) (D u) k) (c u) = 0 := fun k hk u =>
    (q_gen b c D hbz hcz hlow k (by omega) u).2
  -- the three polarised identities
  have ha : tri (b y) (S1 (D z) (D y) (m + 2)) (c w) + tri (b y) (S1 (D z) (D w) (m + 2)) (c y)
      + tri (b w) (S1 (D z) (D y) (m + 2)) (c y) = 0 := by
    have e1 := Γ (m + 2) (le_refl _) (y + w)
    have e2 := Γ (m + 2) (le_refl _) (y + -w)
    have e3 := Γ (m + 2) (le_refl _) w
    simp only [map_add, map_neg, S1_add_right, S1_neg_right, tri_add_left, tri_add_mid,
      tri_add_right, tri_neg_left, tri_neg_mid, tri_neg_right, neg_neg] at e1 e2 e3
    have : (2 : F) * (tri (b y) (S1 (D z) (D y) (m + 2)) (c w)
        + tri (b y) (S1 (D z) (D w) (m + 2)) (c y)
        + tri (b w) (S1 (D z) (D y) (m + 2)) (c y)) = 0 := by
      linear_combination e1 - e2 - 2 * e3
    exact (mul_eq_zero.mp this).resolve_left h2
  have hb' : tri (b y) (S1 (D z) (D w) (m + 1)) (c w) + tri (b w) (S1 (D z) (D y) (m + 1)) (c w)
      + tri (b w) (S1 (D z) (D w) (m + 1)) (c y) = 0 := by
    have e1 := Γ (m + 1) (by omega) (y + w)
    have e2 := Γ (m + 1) (by omega) (y + -w)
    have e3 := Γ (m + 1) (by omega) y
    simp only [map_add, map_neg, S1_add_right, S1_neg_right, tri_add_left, tri_add_mid,
      tri_add_right, tri_neg_left, tri_neg_mid, tri_neg_right, neg_neg] at e1 e2 e3
    have : (2 : F) * (tri (b y) (S1 (D z) (D w) (m + 1)) (c w)
        + tri (b w) (S1 (D z) (D y) (m + 1)) (c w)
        + tri (b w) (S1 (D z) (D w) (m + 1)) (c y)) = 0 := by
      linear_combination e1 + e2 - 2 * e3
    exact (mul_eq_zero.mp this).resolve_left h2
  have hc' := Γ m (by omega) w
  rw [hbw, hcw] at ha hb' hc'
  simp only [tri_vecMul_left, tri_mulVec_right] at ha hb' hc'
  have s1 := S1_sandwich (D z) (D y) (m + 1)
  have s2 := S1_sandwich (D z) (D w) m
  have key : tri (b y) (S1 (D z) (D y) (m + 3)) (c y)
      = tri (b y) (S1 (D z) (D y) (m + 2) * D z + D z * S1 (D z) (D y) (m + 2)) (c y)
        - tri (b y) (D z * S1 (D z) (D y) (m + 1) * D z) (c y) := by
    rw [s1, tri_add_mid]; ring
  have key2 : tri (b y) (S1 (D z) (D w) (m + 2)) (c y)
      = tri (b y) (S1 (D z) (D w) (m + 1) * D z + D z * S1 (D z) (D w) (m + 1)) (c y)
        - tri (b y) (D z * S1 (D z) (D w) m * D z) (c y) := by
    rw [s2, tri_add_mid]; ring
  rw [key]
  simp only [tri_add_mid, Matrix.mul_assoc] at ha hb' hc' key2 ⊢
  linear_combination ha - hb' + hc' - key2

end Line

/-! ### Gradient, Hessian and cubic coefficient on the endpoint kernel -/

section Perm

variable {n : ℕ} (b c : Mn n F →ₗ[F] (ι → F)) (D : Mn n F →ₗ[F] Matrix ι ι F)
  {z : Mn n F} (hbz : b z = 0) (hcz : c z = 0) {r : ℕ}
  (htop : ∀ y : Mn n F, tri (b y) (D y ^ (r + 1)) (c y) = y.permanent)

include hbz hcz htop in
theorem perm_line_gen (y : Mn n F) :
    ∃ R : F[X], ∀ lam : F, permanent (z + lam • y)
      = lam ^ 2 * (tri (b y) (D z ^ (r + 1)) (c y)
        + lam * tri (b y) (S1 (D z) (D y) (r + 1)) (c y) + lam ^ 2 * R.eval lam) := by
  obtain ⟨R, hR⟩ := line_expand b c D hbz hcz (r + 1) y
  exact ⟨R, fun lam => (htop _).symm.trans (hR lam)⟩

include hbz hcz htop in
theorem grad_zero_gen [Infinite F] (p : Cell n) :
    Δ p permanent z = 0 ∧ tri (b (E p)) (D z ^ (r + 1)) (c (E p)) = 0 := by
  obtain ⟨R, hR⟩ := perm_line_gen b c D hbz hcz htop (E p)
  obtain ⟨-, h1, h2⟩ := coeffs_low (permanent z) (Δ p permanent z) 0 _ _ R
    (fun x => by rw [← hR x, affEntry_permanent p z x]; ring)
  exact ⟨h1, h2.symm⟩

include hbz hcz htop in
theorem hess_eq_gen [Infinite F] (p q : Cell n) :
    Δ p (Δ q permanent) z
      = tri (b (E p)) (D z ^ (r + 1)) (c (E q)) + tri (b (E q)) (D z ^ (r + 1)) (c (E p)) := by
  obtain ⟨R, hR⟩ := perm_line_gen b c D hbz hcz htop (E p + E q)
  obtain ⟨-, -, h2⟩ := coeffs_low (permanent z) (Δ p permanent z + Δ q permanent z)
    (Δ p (Δ q permanent) z) _ _ R
    (fun x => by
      rw [← hR x, smul_add, ← add_assoc, affEntry_permanent.two p q z x x]; ring)
  have hp := (grad_zero_gen b c D hbz hcz htop p).2
  have hq := (grad_zero_gen b c D hbz hcz htop q).2
  rw [h2]
  simp only [map_add, tri_add_left, tri_add_right] at hp hq ⊢
  linear_combination hp + hq

include hbz hcz htop in
theorem c3_eq_gen [Infinite F] (y : Mn n F) :
    c3 z y = tri (b y) (S1 (D z) (D y) (r + 1)) (c y) := by
  obtain ⟨R, hR⟩ := perm_line_gen b c D hbz hcz htop y
  exact c3_eq_of_poly z y _ _ R hR

end Perm

/-! ### Degree 7: the Krylov inequality -/

section seven

variable {V : Type*} [AddCommGroup V] [Module F V]
  (b c : V →ₗ[F] (ι → F)) (D : V →ₗ[F] Matrix ι ι F) {z : V}
  (hpol : ∀ k, k ≤ 4 → ∀ y y' : V,
    tri (b y) (D z ^ k) (c y') + tri (b y') (D z ^ k) (c y) = 0)

include hpol in
theorem hyp_zero4 (i j : ℕ) (hij : i + j ≤ 4) (y y' : V) :
    hypB ((Dop D z ^ i) (Φ b c y)) ((Dop D z ^ j) (Φ b c y')) = 0 := by
  rw [hyp_pow]; exact hpol _ hij y y'

include hpol in
/-- The Krylov inequality for degree 7: `dim V + 2k ≤ h + dim K`. -/
theorem krylov_bound_7 [FiniteDimensional F V] {κ : Type*} [Fintype κ] (yv yv' : κ → V)
    (hinj : ∀ a : κ → F,
      (∀ j, ∑ i, a i * (tri (b (yv i)) (D z ^ 5) (c (yv' j))
        + tri (b (yv' j)) (D z ^ 5) (c (yv i))) = 0) → a = 0) :
    finrank F V + 2 * Fintype.card κ
      ≤ Fintype.card ι + finrank F (LinearMap.ker b ⊓ LinearMap.ker c : Submodule F V) := by
  classical
  set L : (κ → F) →ₗ[F] V := Fintype.linearCombination F yv with hL
  have hz := hyp_zero4 b c D hpol
  have h0 : ∀ y : V, Φ b c y = (Dop D z ^ 0) (Φ b c y) := fun y => by simp
  have hΦL : ∀ a : κ → F, Φ b c (L a) = ∑ i, a i • Φ b c (yv i) := by
    intro a
    simp [hL, Fintype.linearCombination_apply, map_sum]
  have hG : ∀ (i j : ℕ), i + j = 5 → ∀ (a : κ → F) (k : κ),
      hypB ((Dop D z ^ i) (Φ b c (L a))) ((Dop D z ^ j) (Φ b c (yv' k)))
        = ∑ l, a l * (tri (b (yv l)) (D z ^ 5) (c (yv' k))
          + tri (b (yv' k)) (D z ^ 5) (c (yv l))) := by
    intro i j hij a k
    rw [hΦL]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hyp_pow, hij]
  have hker : LinearMap.ker (Ξ2 b c D z L)
      ≤ Submodule.map ((LinearMap.inl F (V × (κ → F)) (κ → F)).comp
          (LinearMap.inl F V (κ → F))) (LinearMap.ker b ⊓ LinearMap.ker c) := by
    rintro ⟨⟨y, a⟩, a'⟩ hya
    rw [LinearMap.mem_ker, Ξ2_apply] at hya
    have ha' : a' = 0 := by
      apply hinj
      intro j
      have := congrArg (fun u => hypB u ((Dop D z ^ 3) (Φ b c (yv' j)))) hya
      simp only [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply] at this
      rw [h0 y, hz 0 3 (by norm_num), hz 1 3 (by norm_num), zero_add, zero_add,
        hG 2 3 rfl] at this
      exact this
    subst ha'
    have ha : a = 0 := by
      apply hinj
      intro j
      have := congrArg (fun u => hypB u ((Dop D z ^ 4) (Φ b c (yv' j)))) hya
      simp only [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply] at this
      rw [h0 y, hz 0 4 (by norm_num), zero_add, add_zero, hG 1 4 rfl] at this
      exact this
    subst ha
    simp only [map_zero, add_zero] at hya
    have hb1 : b y = 0 := congrArg Prod.fst hya
    have hc1 : c y = 0 := congrArg Prod.snd hya
    exact ⟨y, ⟨hb1, hc1⟩, rfl⟩
  have hiso := finrank_le_of_isotropic (LinearMap.range (Ξ2 b c D z L)) (by
    rintro _ ⟨⟨⟨y, a⟩, a'⟩, rfl⟩ _ ⟨⟨⟨y', e⟩, e'⟩, rfl⟩
    show hypB (Ξ2 b c D z L ((y, a), a')) (Ξ2 b c D z L ((y', e), e')) = 0
    rw [Ξ2_apply, Ξ2_apply, h0 y, h0 y']
    simp only [map_add, LinearMap.add_apply]
    rw [hz 0 0 (by norm_num), hz 0 1 (by norm_num), hz 0 2 (by norm_num),
      hz 1 0 (by norm_num), hz 1 1 (by norm_num), hz 1 2 (by norm_num),
      hz 2 0 (by norm_num), hz 2 1 (by norm_num), hz 2 2 (by norm_num)]
    simp)
  have r2 := LinearMap.finrank_range_add_finrank_ker (Ξ2 b c D z L)
  have d2 : finrank F ((V × (κ → F)) × (κ → F))
      = finrank F V + Fintype.card κ + Fintype.card κ := by
    simp [Module.finrank_prod]
  have k2 := (Submodule.finrank_mono hker).trans (Submodule.finrank_map_le _ _)
  omega

end seven

end PermN

end
