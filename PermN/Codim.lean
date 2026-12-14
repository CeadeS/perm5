/-
The general codimension case.

If the totally isotropic subspace `U` has dimension `h - c`, then for each `z` in the
endpoint kernel there is a subspace of codimension at most `c` on which the cubic coefficient
`c3 z ·` vanishes and which lies in the kernel of the Hessian at `z`.  The torus degeneration
moves this statement to the points of the pivot subspace.
-/
import PermN.Matching
import PermN.Limit
import PermN.Hyperbolic

open Matrix Finset Polynomial Module

set_option linter.unusedSectionVars false

noncomputable section

namespace PermN

/-! ### Dimension of preimages -/

section Comap

variable {F : Type*} [Field F] {A V : Type*} [AddCommGroup A] [Module F A]
  [AddCommGroup V] [Module F V] [FiniteDimensional F A] [FiniteDimensional F V]

/-- The preimage of a subspace of codimension at most `c` has codimension at most `c`. -/
theorem finrank_comap_ge (f : A →ₗ[F] V) (Y : Submodule F V) (c : ℕ)
    (h : finrank F V ≤ c + finrank F Y) : finrank F A ≤ c + finrank F (Y.comap f) := by
  have r1 := LinearMap.finrank_range_add_finrank_ker (Y.mkQ.comp f)
  have r2 : LinearMap.ker (Y.mkQ.comp f) = Y.comap f := by
    ext a
    simp [LinearMap.mem_ker]
  have r3 := Submodule.finrank_le (LinearMap.range (Y.mkQ.comp f))
  have r4 := Submodule.finrank_quotient_add_finrank Y
  rw [r2] at r1
  omega

/-- The same inside an ambient subspace `H`. -/
theorem finrank_comap_ge' (f : A →ₗ[F] V) (Y H : Submodule F V) (c : ℕ)
    (hY : Y ≤ H) (hf : ∀ a, f a ∈ H) (h : finrank F H ≤ c + finrank F Y) :
    finrank F A ≤ c + finrank F (Y.comap f) := by
  let f' : A →ₗ[F] H := LinearMap.codRestrict H f hf
  let Y' : Submodule F H := Y.comap H.subtype
  have e1 : finrank F Y' = finrank F Y := by
    have : Y'.map H.subtype = Y := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype]
      exact inf_eq_right.mpr hY
    rw [← this]
    exact (Submodule.equivMapOfInjective H.subtype H.injective_subtype Y').finrank_eq
  have e2 : Y'.comap f' = Y.comap f := by
    ext a
    simp [Y', f']
  have := finrank_comap_ge f' Y' c (by rw [e1]; exact h)
  rw [e2] at this
  exact this

end Comap

variable {n : ℕ} {F : Type*} [Field F]

/-! ### Rows of the Hessian -/

/-- The row `p` of the Hessian of the permanent at `z`, applied to `y`. -/
def hessRow (p : Cell n) (z y : Mn n F) : F :=
  ∑ q : Cell n, Δ p (Δ q permanent) z * y q.1 q.2

theorem hessRow_add (p : Cell n) (z y y' : Mn n F) :
    hessRow p z (y + y') = hessRow p z y + hessRow p z y' := by
  simp [hessRow, mul_add, Finset.sum_add_distrib]

theorem hessRow_smul (p : Cell n) (z : Mn n F) (s : F) (y : Mn n F) :
    hessRow p z (s • y) = s * hessRow p z y := by
  simp only [hessRow, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

theorem hessRow_τ (p : Cell n) (t : F) (z y : Mn n F) :
    t ^ wt p * hessRow p (τ t z) (τ t y) = t ^ Wn n * hessRow p z y := by
  simp only [hessRow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h := (((good_permanent (R := F) (n := n)).diff q).diff p).hom t z
  rw [τ_apply]
  have e : wt (q.1, q.2) = wt q := rfl
  rw [e]
  rw [zero_add, pow_add] at h
  linear_combination y q.1 q.2 * h

theorem hessRow_submatrix (ρ γ : Equiv.Perm (Fin n)) (p : Cell n) (z y : Mn n F) :
    hessRow p (z.submatrix ρ γ) (y.submatrix ρ γ) = hessRow (ρ p.1, γ p.2) z y := by
  simp only [hessRow, sub2, submatrix_apply]
  exact (Equiv.prodCongr ρ γ).sum_comp
    (fun q : Cell n => Δ (ρ p.1, γ p.2) (Δ q permanent) z * y q.1 q.2)

/-- Matrices as functions on cells. -/
def toM : (Cell n → F) ≃ₗ[F] Mn n F where
  toFun y := Matrix.of fun i j => y (i, j)
  invFun M := fun p => M p.1 p.2
  map_add' y y' := by ext i j; simp
  map_smul' s y := by ext i j; simp
  left_inv y := by funext p; simp
  right_inv M := by ext i j; simp

theorem toM_apply (y : Cell n → F) (i j : Fin n) : toM y i j = y (i, j) := rfl

/-! ### Torus degeneration of a family of subspaces -/

/-- **Torus degeneration in codimension `c`.**  Let `L z` have rank at most `c` for `z ∈ K`,
and assume that on the kernel of `L z` the cubic coefficient and the Hessian rows at `z`
vanish.  Then at each point of the pivot subspace there is a subspace of codimension at most
`c` with the same two properties. -/
theorem torus_codim [Infinite F] (K : Submodule F (Mn n F)) {q : ℕ}
    (L : Mn n F →ₗ[F] Mn n F →ₗ[F] (Fin q → F)) (c : ℕ)
    (hrank : ∀ z ∈ K, finrank F (LinearMap.range (L z)) ≤ c)
    (hc3 : ∀ z ∈ K, ∀ y, L z y = 0 → c3 z y = 0)
    (hH : ∀ z ∈ K, ∀ y, L z y = 0 → ∀ p : Cell n, hessRow p z y = 0)
    (coef : Cell n → F) :
    ∃ Y : Submodule F (Mn n F), n * n ≤ c + finrank F Y ∧ ∀ y ∈ Y,
      c3 (∑ p ∈ pivots K, coef p • E p) y = 0 ∧
      ∀ p : Cell n, hessRow p (∑ p ∈ pivots K, coef p • E p) y = 0 := by
  obtain ⟨v, hvK, hv1, hv0⟩ := exists_pivot_vectors K
  let M := 2 * (n * n)
  let A : Fin q → Cell n → F[X] := fun k s =>
    ∑ r ∈ pivots K, C (coef r * L (v r) (E s) k) * X ^ (M - wt r - wt s)
  have hA : ∀ t : F, t ≠ 0 → ∀ y : Cell n → F,
      Amap A t y = t ^ M • L (kvec K coef v t) (τ t⁻¹ (toM y)) := by
    intro t ht y
    funext k
    have hlin := lin_eq_sum ((LinearMap.proj k).comp (L (kvec K coef v t))) (τ t⁻¹ (toM y))
    simp only [LinearMap.comp_apply, LinearMap.proj_apply] at hlin
    simp only [Amap, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
    rw [hlin, ← Fintype.sum_prod_type', Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [A, kvec, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, map_sum, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, τ_apply, toM_apply,
      Finset.sum_apply, Pi.smul_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hle : wt r + wt s ≤ M := by
      have h1 := wt_lt r
      have h2 := wt_lt s
      omega
    have hpow : t ^ M = t ^ (M - wt r - wt s) * t ^ wt r * t ^ wt s := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    rw [hpow, inv_pow, inv_pow]
    field_simp
  have hrk : ∀ t : F, t ≠ 0 → finrank F (LinearMap.range (Amap A t)) ≤ c := by
    intro t ht
    refine le_trans (Submodule.finrank_mono ?_) (hrank (kvec K coef v t) (kvec_mem hvK t))
    rintro _ ⟨y, rfl⟩
    rw [hA t ht y]
    exact Submodule.smul_mem _ _ ⟨_, rfl⟩
  obtain ⟨Y', hdim, hY'⟩ := limit_kernel A c hrk
  refine ⟨Y'.map (toM : (Cell n → F) ≃ₗ[F] Mn n F).toLinearMap, ?_, ?_⟩
  · have e1 : finrank F (Y'.map (toM : (Cell n → F) ≃ₗ[F] Mn n F).toLinearMap) = finrank F Y' :=
      LinearEquiv.finrank_map_eq toM Y'
    have e2 : Fintype.card (Cell n) = n * n := by simp
    rw [e1, ← e2]
    exact hdim
  · rintro _ ⟨y', hy', rfl⟩
    obtain ⟨Yp, hYp0, hYpA⟩ := hY' y' hy'
    have hY0 : (Matrix.of fun i j => (Yp (i, j)).eval 0) = toM y' := by
      ext i j
      simp [toM_apply, hYp0]
    -- at `t ≠ 0` the vector `Yp t` lies in `τ_t` of the kernel of `L (kvec t)`
    have hker : ∀ t : F, t ≠ 0 →
        L (kvec K coef v t) (τ t⁻¹ (Matrix.of fun i j => (Yp (i, j)).eval t)) = 0 := by
      intro t ht
      have h1 : Amap A t (fun s => (Yp s).eval t) = 0 := by
        funext k
        have := congrArg (eval t) (hYpA k)
        simp only [eval_finsetSum, eval_mul, eval_zero] at this
        simpa [Amap] using this
      rw [hA t ht] at h1
      have h2 := (smul_eq_zero.mp h1).resolve_left (pow_ne_zero _ ht)
      exact h2
    refine ⟨?_, fun p => ?_⟩
    · have h := eval_zero_of_forall_ne
        (c3 (Matrix.of fun i j => Zp K coef v (i, j)) (Matrix.of fun i j => Yp (i, j)))
        (fun t ht => by
          rw [c3_eval]
          have h2 := hc3 _ (kvec_mem hvK t) _ (hker t ht)
          have h3 := c3_τ t (kvec K coef v t)
            (τ t⁻¹ (Matrix.of fun i j => (Yp (i, j)).eval t))
          rw [h2, mul_zero, τ_τ_inv ht] at h3
          rw [Zp_eval_ne hv0 ht]
          exact h3)
      rw [c3_eval, hY0, Zp_eval_zero hv1] at h
      exact h
    · have hG : ∀ s : Cell n, ∃ G : F[X], ∀ t, G.eval t
          = Δ p (Δ s permanent) (Matrix.of fun i j => (Zp K coef v (i, j)).eval t) := fun s =>
        exists_poly_of_mem (((good_permanent (R := F) (n := n)).diff s).diff p).poly _
      choose G hG using hG
      have h := eval_zero_of_forall_ne (∑ s : Cell n, G s * Yp s) (fun t ht => by
        have h2 := hH _ (kvec_mem hvK t) _ (hker t ht) p
        have h3 := hessRow_τ p t (kvec K coef v t)
          (τ t⁻¹ (Matrix.of fun i j => (Yp (i, j)).eval t))
        rw [h2, mul_zero, τ_τ_inv ht, ← Zp_eval_ne hv0 ht] at h3
        have h4 := (mul_eq_zero.mp h3).resolve_left (pow_ne_zero _ ht)
        rw [eval_finsetSum]
        simp only [eval_mul, hG]
        exact h4)
      rw [eval_finsetSum] at h
      simp only [eval_mul, hG, Zp_eval_zero hv1, hYp0] at h
      exact h

/-! ### Transport to a pattern in standard position -/

section Pattern

variable [Infinite F] (K : Submodule F (Mn n F))
  (P : Cell n → Prop) [DecidablePred P] (ρ γ : Equiv.Perm (Fin n))
  (hemb : ∀ p, P p → (ρ p.1, γ p.2) ∈ pivots K)

include hemb in
theorem pattern_codim {q : ℕ} (L : Mn n F →ₗ[F] Mn n F →ₗ[F] (Fin q → F)) (c : ℕ)
    (hrank : ∀ z ∈ K, finrank F (LinearMap.range (L z)) ≤ c)
    (hc3 : ∀ z ∈ K, ∀ y, L z y = 0 → c3 z y = 0)
    (hH : ∀ z ∈ K, ∀ y, L z y = 0 → ∀ p : Cell n, hessRow p z y = 0) :
    ∃ Y : Submodule F (Mn n F), n * n ≤ c + finrank F Y ∧ ∀ y ∈ Y,
      c3 (Ind F P) y = 0 ∧ ∀ p : Cell n, hessRow p (Ind F P) y = 0 := by
  obtain ⟨coef, hcoef⟩ := z0_span (F := F) ρ γ P (pivots K) hemb
  obtain ⟨Y, hdim, hY⟩ := torus_codim K L c hrank hc3 hH coef
  rw [← hcoef] at hY
  let e : Mn n F ≃ₗ[F] Mn n F := reindexLinearEquiv F F ρ.symm γ.symm
  have he : ∀ y : Mn n F, e y = y.submatrix ρ γ := fun y => by
    simp [e, reindexLinearEquiv_apply, reindex_apply]
  refine ⟨Y.map e.toLinearMap, ?_, ?_⟩
  · have : finrank F (Y.map e.toLinearMap) = finrank F Y := LinearEquiv.finrank_map_eq e Y
    rw [this]; exact hdim
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨h1, h2⟩ := hY y hy
    refine ⟨?_, fun p => ?_⟩
    · show c3 (Ind F P) (e y) = 0
      rw [he, ← z0_submatrix ρ γ P, c3_submatrix]
      exact h1
    · show hessRow p (Ind F P) (e y) = 0
      rw [he, ← z0_submatrix ρ γ P, hessRow_submatrix]
      exact h2 _

end Pattern

/-! ### The family of subspaces from a normal form -/

section Krylov

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : Type*} [AddCommGroup V] [Module F V]
  (b c : V →ₗ[F] (ι → F)) (D : V →ₗ[F] Matrix ι ι F)

/-- There is a bilinear map `L` such that `L z y = 0` forces `𝒟_z Φ(y) ∈ U`, and such that the
rank of `L z` is at most `h - dim U` for `z` in the endpoint kernel. -/
theorem exists_codim_map [FiniteDimensional F V] (hQ0 : ∀ y, b y ⬝ᵥ c y = 0)
    (hQ1 : ∀ y, tri (b y) (D y) (c y) = 0) (hQ2 : ∀ y, tri (b y) (D y ^ 2) (c y) = 0)
    (h2 : (2 : F) ≠ 0) :
    ∃ (q : ℕ) (L : V →ₗ[F] V →ₗ[F] (Fin q → F)),
      (∀ z, b z = 0 → c z = 0 → finrank F (LinearMap.range (L z)) + finrank F V
        ≤ Fintype.card ι + finrank F (LinearMap.ker b ⊓ LinearMap.ker c : Submodule F V)) ∧
      (∀ z y, L z y = 0 → ∃ w, b w = b y ᵥ* D z ∧ c w = D z *ᵥ c y) := by
  let U : Submodule F ((ι → F) × (ι → F)) := LinearMap.range (Φ b c)
  let bas := Module.finBasis F (((ι → F) × (ι → F)) ⧸ U)
  let π : ((ι → F) × (ι → F)) →ₗ[F] (Fin (finrank F (((ι → F) × (ι → F)) ⧸ U)) → F) :=
    bas.equivFun.toLinearMap.comp U.mkQ
  have hπ : ∀ x, π x = 0 ↔ x ∈ U := by
    intro x
    simp only [π, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let L : V →ₗ[F] V →ₗ[F] (Fin (finrank F (((ι → F) × (ι → F)) ⧸ U)) → F) :=
    LinearMap.mk₂ F (fun z y => π (Dop D z (Φ b c y)))
      (by intro z z' y; rw [Dop_add_left, map_add])
      (by intro s z y; rw [Dop_smul_left, map_smul])
      (by intro z y y'; rw [map_add, map_add, map_add])
      (by intro s z y; rw [map_smul, map_smul, map_smul])
  have hL : ∀ z y, L z y = π (Dop D z (Φ b c y)) := fun _ _ => rfl
  refine ⟨_, L, ?_, ?_⟩
  · intro z hbz hcz
    set R : Submodule F ((ι → F) × (ι → F)) := LinearMap.range (Ψ b c D z LinearMap.id) with hR
    have hUR : U ≤ R := by
      rintro _ ⟨y, rfl⟩
      refine ⟨(y, 0), ?_⟩
      rw [Ψ_apply]
      simp [Φ]
    have hiso := finrank_le_of_isotropic R
      (range_isotropic b c D hQ0 hQ1 hQ2 h2 hbz hcz (LinearMap.id : V →ₗ[F] V))
    have r1 := LinearMap.finrank_range_add_finrank_ker (Φ b c)
    have r2 : LinearMap.ker (Φ b c) = LinearMap.ker b ⊓ LinearMap.ker c := LinearMap.ker_prod b c
    rw [r2] at r1
    -- restriction of `π` to `R`
    let πR : R →ₗ[F] _ := π.domRestrict R
    have r3 := LinearMap.finrank_range_add_finrank_ker πR
    have hrange : LinearMap.range (L z) ≤ LinearMap.range πR := by
      rintro _ ⟨y, rfl⟩
      refine ⟨⟨Dop D z (Φ b c y), ⟨(0, y), ?_⟩⟩, rfl⟩
      rw [Ψ_apply]
      simp [Φ, Dop]
    have r4 := Submodule.finrank_mono hrange
    let j : U →ₗ[F] LinearMap.ker πR :=
      LinearMap.codRestrict (LinearMap.ker πR) (Submodule.inclusion hUR)
        (fun u => by
          rw [LinearMap.mem_ker]
          exact (hπ _).mpr u.2)
    have hj : Function.Injective j := by
      intro u u' h
      have := congrArg (fun x : LinearMap.ker πR => ((x : R) : (ι → F) × (ι → F))) h
      exact Subtype.ext this
    have r5 := LinearMap.finrank_le_finrank_of_injective hj
    have r6 : finrank F U = finrank F (LinearMap.range (Φ b c)) := rfl
    omega
  · intro z y hzy
    rw [hL, hπ] at hzy
    obtain ⟨w, hw⟩ := hzy
    exact ⟨w, congrArg Prod.fst hw, congrArg Prod.snd hw⟩

end Krylov

section Hess

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (b c : Mn n F →ₗ[F] (ι → F)) (D : Mn n F →ₗ[F] Matrix ι ι F)

/-- If `𝒟_z Φ(y) ∈ U`, then `y` is in the kernel of the Hessian at `z`. -/
theorem hessRow_eq_zero {z y w : Mn n F} (r : ℕ)
    (hess : ∀ p q : Cell n, Δ p (Δ q permanent) z
      = tri (b (E p)) (D z ^ (r + 1)) (c (E q)) + tri (b (E q)) (D z ^ (r + 1)) (c (E p)))
    (hpol : ∀ y y' : Mn n F,
      tri (b y) (D z ^ r) (c y') + tri (b y') (D z ^ r) (c y) = 0)
    (hbw : b w = b y ᵥ* D z) (hcw : c w = D z *ᵥ c y) (p : Cell n) :
    hessRow p z y = 0 := by
  let ℓ : Mn n F →ₗ[F] F :=
    { toFun := fun y => tri (b (E p)) (D z ^ (r + 1)) (c y) + tri (b y) (D z ^ (r + 1)) (c (E p))
      map_add' := fun y y' => by
        simp only [map_add, tri_add_left, tri_add_right]; ring
      map_smul' := fun s y => by
        simp only [map_smul, tri_smul_left, tri_smul_right, RingHom.id_apply, smul_eq_mul]; ring }
  have h1 : hessRow p z y = ℓ y := by
    rw [lin_eq_sum ℓ y, ← Fintype.sum_prod_type', hessRow]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hess p q, mul_comm]
    rfl
  rw [h1]
  have h2 := hpol (E p) w
  rw [hbw, hcw, tri_vecMul_left, tri_mulVec_right, ← pow_succ, ← pow_succ'] at h2
  exact h2

end Hess

end PermN

end
