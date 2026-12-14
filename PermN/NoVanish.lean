/-
Cubic forms that do not vanish on large subspaces:
the `3 × 3` permanent (codimension 2), the sum `T34` of the four `3 × 3` subpermanents of a
`3 × 4` matrix (codimension 3), and the form `D3 = x₀x₁x₂ + x₃x₄x₅ + x₆x₇x₈` (codimension 1).
-/
import PermN.Codim

open Matrix Finset Polynomial Module

set_option linter.unusedSectionVars false

noncomputable section

namespace PermN

variable {n : ℕ} {F : Type*} [Field F]

/-! ### The data produced by the codimension theorem -/

/-- At the point `z` there is a subspace of codimension at most `c`, inside the kernel of the
Hessian, on which the cubic coefficient vanishes. -/
def CodimData (c : ℕ) (z : Mn n F) : Prop :=
  ∃ Y : Submodule F (Mn n F), n * n ≤ c + finrank F Y ∧ ∀ y ∈ Y,
    c3 z y = 0 ∧ ∀ p : Cell n, hessRow p z y = 0

theorem CodimData.mono {c c' : ℕ} {z : Mn n F} (h : c ≤ c') :
    CodimData c z → CodimData c' z :=
  fun ⟨Y, hd, hY⟩ => ⟨Y, by omega, hY⟩

theorem linePoly_transpose (z y : Mn n F) : linePoly zᵀ yᵀ = linePoly z y := by
  have e : (Matrix.of fun i j => C (zᵀ i j) + X * C (yᵀ i j) : Mn n F[X])
      = (Matrix.of fun i j => C (z i j) + X * C (y i j) : Mn n F[X])ᵀ := by
    ext i j
    simp
  rw [linePoly, e, permanent_transpose, linePoly]

theorem c3_transpose (z y : Mn n F) : c3 zᵀ yᵀ = c3 z y := by
  rw [c3, linePoly_transpose, c3]

theorem E_transpose (p : Cell n) : (E p : Mn n F)ᵀ = E (p.2, p.1) := by
  ext i j
  simp [E_apply, and_comm]

theorem Δ_transpose {g g' : Mn n F → F} (h : ∀ z, g zᵀ = g' z) (p : Cell n) (z : Mn n F) :
    Δ p g zᵀ = Δ (p.2, p.1) g' z := by
  have e : (z + E (p.2, p.1))ᵀ = zᵀ + E p := by
    rw [transpose_add, E_transpose]
  simp only [Δ]
  rw [← h, ← h, e]

theorem hessRow_transpose (p : Cell n) (z y : Mn n F) :
    hessRow p zᵀ yᵀ = hessRow (p.2, p.1) z y := by
  have h2 : ∀ q : Cell n, Δ p (Δ q permanent) zᵀ
      = Δ (p.2, p.1) (Δ (q.2, q.1) permanent) z := fun q =>
    Δ_transpose (fun z => Δ_transpose permanent_transpose q z) p z
  simp only [hessRow, transpose_apply, h2]
  exact (Equiv.prodComm (Fin n) (Fin n)).sum_comp
    (fun q : Cell n => Δ (p.2, p.1) (Δ q permanent) z * y q.1 q.2)

theorem CodimData.transpose {c : ℕ} {z : Mn n F} (h : CodimData c zᵀ) : CodimData c z := by
  obtain ⟨Y, hd, hY⟩ := h
  let e : Mn n F ≃ₗ[F] Mn n F := transposeLinearEquiv (Fin n) (Fin n) F F
  refine ⟨Y.map e.toLinearMap, by rw [LinearEquiv.finrank_map_eq e Y]; exact hd, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨h1, h2⟩ := hY y hy
  refine ⟨?_, fun p => ?_⟩
  · show c3 z yᵀ = 0
    rw [← c3_transpose, transpose_transpose]
    exact h1
  · show hessRow p z yᵀ = 0
    have h := hessRow_transpose (p.2, p.1) z yᵀ
    rw [transpose_transpose] at h
    exact h.symm.trans (h2 _)

theorem Ind_PT (P : Cell n → Prop) [DecidablePred P] : Ind F (PT P) = (Ind F P)ᵀ := by
  ext i j
  simp [Ind, PT]

/-! ### The `3 × 3` permanent -/

theorem ind_diag_three : (Ind F (Pdiag (n := 3) 3) : Mn 3 F) = 1 := by
  ext i j
  simp only [Ind, Pdiag, Matrix.of_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h
    simp
  · have : ¬(i.val = j.val) := fun h' => h (Fin.ext h')
    simp [h, this]

/-- The `3 × 3` permanent does not vanish on a subspace of codimension at most 2. -/
theorem no_codim2_perm3 [Infinite F] (Y : Submodule F (Mn 3 F)) (hdim : 7 ≤ finrank F Y)
    (hY : ∀ y ∈ Y, y.permanent = 0) : False := by
  have hc := finrank_le_card_pivots Y
  obtain ⟨ρ, γ, hemb⟩ := emb_diag (pivots Y) 3 (le_refl 3) (by omega)
  obtain ⟨coef, hcoef⟩ := z0_span (F := F) ρ γ (Pdiag 3) (pivots Y) hemb
  have h := torus Y (good_permanent (R := F) (n := 3)).poly good_permanent.hom hY coef
  rw [← hcoef, ← permanent_submatrix ρ γ, z0_submatrix, ind_diag_three, permanent_one] at h
  exact one_ne_zero h

/-! ### Linear algebra tools -/

/-- Finitely many linear forms, none of which vanishes on `X`, have a common point of `X`
where none of them vanishes. -/
theorem exists_avoid [Infinite F] {V : Type*} [AddCommGroup V] [Module F V] (X : Submodule F V)
    {ι' : Type*} (s : Finset ι') (φ : ι' → V →ₗ[F] F) (h : ∀ i ∈ s, ∃ x ∈ X, φ i x ≠ 0) :
    ∃ x ∈ X, ∀ i ∈ s, φ i x ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, X.zero_mem, by simp⟩
  | insert i s hi ih =>
    obtain ⟨x, hxX, hx⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    obtain ⟨y, hyX, hy⟩ := h i (Finset.mem_insert_self i s)
    let B : Finset F := (insert i s).image (fun j => -(φ j x) / φ j y)
    obtain ⟨lam, hlam⟩ := Infinite.exists_notMem_finset B
    refine ⟨x + lam • y, X.add_mem hxX (X.smul_mem _ hyX), fun j hj hzero => ?_⟩
    rw [map_add, map_smul, smul_eq_mul] at hzero
    by_cases hjy : φ j y = 0
    · rw [hjy, mul_zero, add_zero] at hzero
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact hy hjy
      · exact hx j hjs hzero
    · apply hlam
      refine Finset.mem_image.mpr ⟨j, hj, ?_⟩
      rw [div_eq_iff hjy]
      linear_combination -hzero

/-- A subspace of a product is at most as large as its part in the first factor plus its
projection to the second factor. -/
theorem finrank_le_comap_add_map {A B : Type*} [AddCommGroup A] [Module F A] [AddCommGroup B]
    [Module F B] [FiniteDimensional F A] [FiniteDimensional F B] (Y : Submodule F (A × B)) :
    finrank F Y ≤ finrank F (Y.comap (LinearMap.inl F A B))
      + finrank F (Y.map (LinearMap.snd F A B)) := by
  let g : Y →ₗ[F] B := (LinearMap.snd F A B).comp Y.subtype
  have r1 := LinearMap.finrank_range_add_finrank_ker g
  have r2 : LinearMap.range g = Y.map (LinearMap.snd F A B) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hk : ∀ x : LinearMap.ker g, ((x : Y) : A × B).2 = 0 := fun x => LinearMap.mem_ker.mp x.2
  let j : LinearMap.ker g →ₗ[F] Y.comap (LinearMap.inl F A B) :=
    LinearMap.codRestrict _
      ((LinearMap.fst F A B).comp (Y.subtype.comp (LinearMap.ker g).subtype)) (fun x => by
        show (LinearMap.inl F A B) ((x : Y) : A × B).1 ∈ Y
        have : (LinearMap.inl F A B) ((x : Y) : A × B).1 = ((x : Y) : A × B) :=
          Prod.ext rfl (hk x).symm
        rw [this]
        exact (x : Y).2)
  have hj : Function.Injective j := by
    intro x x' h
    have h1 : ((x : Y) : A × B).1 = ((x' : Y) : A × B).1 := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext (Prod.ext h1 ((hk x).trans (hk x').symm)))
  have r3 := LinearMap.finrank_le_finrank_of_injective hj
  rw [r2] at r1
  omega

/-- If `U₀` is orthogonal to `m U₁`, then `dim U₀ + dim U₁ ≤ N + dim ker m`. -/
theorem finrank_add_le_of_orth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : (ι → F) →ₗ[F] (ι → F)) (U0 U1 : Submodule F (ι → F))
    (h : ∀ u ∈ U0, ∀ v ∈ U1, u ⬝ᵥ m v = 0) :
    finrank F U0 + finrank F U1 ≤ Fintype.card ι + finrank F (LinearMap.ker m) := by
  let g : (U0 × U1) →ₗ[F] (ι → F) × (ι → F) :=
    (U0.subtype.comp (LinearMap.fst F U0 U1)).prod
      (m.comp (U1.subtype.comp (LinearMap.snd F U0 U1)))
  have hg : ∀ x : U0 × U1, g x = ((x.1 : ι → F), m (x.2 : ι → F)) := fun _ => rfl
  have hiso := finrank_le_of_isotropic (LinearMap.range g) (by
    rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩
    rw [hg, hg]
    show (x.1 : ι → F) ⬝ᵥ m (x'.2 : ι → F) + (x'.1 : ι → F) ⬝ᵥ m (x.2 : ι → F) = 0
    rw [h _ x.1.2 _ x'.2.2, h _ x'.1.2 _ x.2.2, add_zero])
  have r1 := LinearMap.finrank_range_add_finrank_ker g
  have hk : ∀ x : LinearMap.ker g, ((x : U0 × U1).1 : ι → F) = 0 ∧
      m ((x : U0 × U1).2 : ι → F) = 0 := fun x => by
    have := LinearMap.mem_ker.mp x.2
    rw [hg] at this
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  let j : LinearMap.ker g →ₗ[F] LinearMap.ker m :=
    LinearMap.codRestrict (LinearMap.ker m)
      (U1.subtype.comp ((LinearMap.snd F U0 U1).comp (LinearMap.ker g).subtype))
      (fun x => LinearMap.mem_ker.mpr (hk x).2)
  have hj : Function.Injective j := by
    intro x x' hxx
    have h2 : (((x : U0 × U1).2 : ι → F)) = ((x' : U0 × U1).2 : ι → F) := by
      have := congrArg (fun y : LinearMap.ker m => (y : ι → F)) hxx
      exact this
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext ((hk x).1.trans (hk x').1.symm)
    · exact Subtype.ext h2
  have r2 := LinearMap.finrank_le_finrank_of_injective hj
  have r3 : finrank F (U0 × U1) = finrank F U0 + finrank F U1 := Module.finrank_prod
  omega

/-! ### The sum of the `3 × 3` subpermanents of a `3 × 4` matrix -/

/-- `T34 u v w = ∑ u_a v_b w_c` over pairwise distinct `a, b, c`: the sum of the four `3 × 3`
subpermanents of the matrix with rows `u, v, w`. -/
def T34 (u v w : Fin 4 → F) : F :=
  ∑ a, ∑ b, ∑ c, if a ≠ b ∧ a ≠ c ∧ b ≠ c then u a * v b * w c else 0

theorem T34_expand (u v w : Fin 4 → F) : T34 u v w =
    u 0 * v 1 * (w 2 + w 3) + u 0 * v 2 * (w 1 + w 3) + u 0 * v 3 * (w 1 + w 2) + u 1 * v 0 * (w 2 + w 3)
      + u 1 * v 2 * (w 0 + w 3) + u 1 * v 3 * (w 0 + w 2) + u 2 * v 0 * (w 1 + w 3) + u 2 * v 1 * (w 0 + w 3)
      + u 2 * v 3 * (w 0 + w 1) + u 3 * v 0 * (w 1 + w 2) + u 3 * v 1 * (w 0 + w 2) + u 3 * v 2 * (w 0 + w 1) := by
  simp [T34, Fin.sum_univ_four]
  ring

theorem T34_swap23 (u v w : Fin 4 → F) : T34 u w v = T34 u v w := by
  simp only [T34_expand]; ring

theorem T34_rot (u v w : Fin 4 → F) : T34 v w u = T34 u v w := by
  simp only [T34_expand]; ring

theorem T34_polar (a u' u b v w : Fin 4 → F) :
    T34 (a + u' + u) (b + v) w - T34 (a + u') (b + v) w - T34 (a + u) b w + T34 a b w
      = T34 u v w := by
  simp only [T34_expand, Pi.add_apply]; ring

/-- The permanent of a `4 × 4` matrix whose first row consists of ones. -/
theorem perm4_ones (M : Matrix (Fin 4) (Fin 4) F) (h : ∀ j, M 0 j = 1) :
    M.permanent = T34 (M 1) (M 2) (M 3) := by
  rw [T34_expand]
  simp [permanent_succ, Fin.sum_univ_succ, Equiv.swap_apply_def, h]
  ring

/-- The matrix of the bilinear form `(u, v) ↦ T34 u v w`. -/
def Mw (w : Fin 4 → F) : Matrix (Fin 4) (Fin 4) F :=
  Matrix.of fun a b => if a ≠ b then ∑ c, if c ≠ a ∧ c ≠ b then w c else 0 else 0

theorem Mw_mulVec (w x : Fin 4 → F) : Mw w *ᵥ x = ![
    (w 2 + w 3) * x 1 + (w 1 + w 3) * x 2 + (w 1 + w 2) * x 3,
    (w 2 + w 3) * x 0 + (w 0 + w 3) * x 2 + (w 0 + w 2) * x 3,
    (w 1 + w 3) * x 0 + (w 0 + w 3) * x 1 + (w 0 + w 1) * x 3,
    (w 1 + w 2) * x 0 + (w 0 + w 2) * x 1 + (w 0 + w 1) * x 2] := by
  funext k
  fin_cases k <;> simp [Mw, mulVec, dotProduct, Fin.sum_univ_four] <;> ring

theorem T34_eq_dot (u v w : Fin 4 → F) : T34 u v w = u ⬝ᵥ (Mw w).mulVecLin v := by
  rw [Matrix.mulVecLin_apply, Mw_mulVec, T34_expand]
  simp [dotProduct, Fin.sum_univ_four]
  ring

/-- If three of the pair sums `w_x + w_d` are nonzero, the kernel of `Mw w` has dimension at
most one. -/
theorem ker_Mw_le_one (h2 : (2 : F) ≠ 0) (w : Fin 4 → F) (d : Fin 4)
    (hw : ∀ x, x ≠ d → w x + w d ≠ 0) :
    finrank F (LinearMap.ker (Mw w).mulVecLin) ≤ 1 := by
  let pr : LinearMap.ker (Mw w).mulVecLin →ₗ[F] F :=
    (LinearMap.proj d).comp (Submodule.subtype _)
  have hinj : Function.Injective pr := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x, hx⟩ hxd
    have hxd : x d = 0 := hxd
    have hx' : Mw w *ᵥ x = 0 := LinearMap.mem_ker.mp hx
    rw [Mw_mulVec] at hx'
    have e0 : (w 2 + w 3) * x 1 + (w 1 + w 3) * x 2 + (w 1 + w 2) * x 3 = 0 := congrFun hx' 0
    have e1 : (w 2 + w 3) * x 0 + (w 0 + w 3) * x 2 + (w 0 + w 2) * x 3 = 0 := congrFun hx' 1
    have e2 : (w 1 + w 3) * x 0 + (w 0 + w 3) * x 1 + (w 0 + w 1) * x 3 = 0 := congrFun hx' 2
    have e3 : (w 1 + w 2) * x 0 + (w 0 + w 2) * x 1 + (w 0 + w 1) * x 2 = 0 := congrFun hx' 3
    apply Subtype.ext
    show x = 0
    fin_cases d
    · have PAB : (w 0 + w 3) ≠ 0 := (by have := hw 3 (by decide); rwa [add_comm] at this)
      have PAC : (w 0 + w 2) ≠ 0 := (by have := hw 2 (by decide); rwa [add_comm] at this)
      have PBC : (w 0 + w 1) ≠ 0 := (by have := hw 1 (by decide); rwa [add_comm] at this)
      have hd : x 0 = 0 := hxd
      have hA : (2 * (w 0 + w 3) * (w 0 + w 2)) * x 1 = 0 := by
        linear_combination (-(w 0 + w 1)) * e1 + (w 0 + w 3) * e3 + (w 0 + w 2) * e2
          + ((w 0 + w 1) * (w 2 + w 3) - (w 0 + w 3) * (w 1 + w 2) - (w 0 + w 2) * (w 1 + w 3)) * hd
      have xa : x 1 = 0 :=
        (mul_eq_zero.mp hA).resolve_left (mul_ne_zero (mul_ne_zero h2 PAB) PAC)
      have hB : (w 0 + w 1) * x 2 = 0 := by
        linear_combination e3 - (w 0 + w 2) * xa - (w 1 + w 2) * hd
      have hC : (w 0 + w 1) * x 3 = 0 := by
        linear_combination e2 - (w 0 + w 3) * xa - (w 1 + w 3) * hd
      have xb : x 2 = 0 := (mul_eq_zero.mp hB).resolve_left PBC
      have xc : x 3 = 0 := (mul_eq_zero.mp hC).resolve_left PBC
      funext k
      fin_cases k
      · exact hd
      · exact xa
      · exact xb
      · exact xc
    · have PAB : (w 1 + w 3) ≠ 0 := (by have := hw 3 (by decide); rwa [add_comm] at this)
      have PAC : (w 1 + w 2) ≠ 0 := (by have := hw 2 (by decide); rwa [add_comm] at this)
      have PBC : (w 0 + w 1) ≠ 0 := hw 0 (by decide)
      have hd : x 1 = 0 := hxd
      have hA : (2 * (w 1 + w 3) * (w 1 + w 2)) * x 0 = 0 := by
        linear_combination (-(w 0 + w 1)) * e0 + (w 1 + w 3) * e3 + (w 1 + w 2) * e2
          + ((w 0 + w 1) * (w 2 + w 3) - (w 1 + w 3) * (w 0 + w 2) - (w 1 + w 2) * (w 0 + w 3)) * hd
      have xa : x 0 = 0 :=
        (mul_eq_zero.mp hA).resolve_left (mul_ne_zero (mul_ne_zero h2 PAB) PAC)
      have hB : (w 0 + w 1) * x 2 = 0 := by
        linear_combination e3 - (w 1 + w 2) * xa - (w 0 + w 2) * hd
      have hC : (w 0 + w 1) * x 3 = 0 := by
        linear_combination e2 - (w 1 + w 3) * xa - (w 0 + w 3) * hd
      have xb : x 2 = 0 := (mul_eq_zero.mp hB).resolve_left PBC
      have xc : x 3 = 0 := (mul_eq_zero.mp hC).resolve_left PBC
      funext k
      fin_cases k
      · exact xa
      · exact hd
      · exact xb
      · exact xc
    · have PAB : (w 2 + w 3) ≠ 0 := (by have := hw 3 (by decide); rwa [add_comm] at this)
      have PAC : (w 1 + w 2) ≠ 0 := hw 1 (by decide)
      have PBC : (w 0 + w 2) ≠ 0 := hw 0 (by decide)
      have hd : x 2 = 0 := hxd
      have hA : (2 * (w 2 + w 3) * (w 1 + w 2)) * x 0 = 0 := by
        linear_combination (-(w 0 + w 2)) * e0 + (w 2 + w 3) * e3 + (w 1 + w 2) * e1
          + ((w 0 + w 2) * (w 1 + w 3) - (w 2 + w 3) * (w 0 + w 1) - (w 1 + w 2) * (w 0 + w 3)) * hd
      have xa : x 0 = 0 :=
        (mul_eq_zero.mp hA).resolve_left (mul_ne_zero (mul_ne_zero h2 PAB) PAC)
      have hB : (w 0 + w 2) * x 1 = 0 := by
        linear_combination e3 - (w 1 + w 2) * xa - (w 0 + w 1) * hd
      have hC : (w 0 + w 2) * x 3 = 0 := by
        linear_combination e1 - (w 2 + w 3) * xa - (w 0 + w 3) * hd
      have xb : x 1 = 0 := (mul_eq_zero.mp hB).resolve_left PBC
      have xc : x 3 = 0 := (mul_eq_zero.mp hC).resolve_left PBC
      funext k
      fin_cases k
      · exact xa
      · exact xb
      · exact hd
      · exact xc
    · have PAB : (w 2 + w 3) ≠ 0 := hw 2 (by decide)
      have PAC : (w 1 + w 3) ≠ 0 := hw 1 (by decide)
      have PBC : (w 0 + w 3) ≠ 0 := hw 0 (by decide)
      have hd : x 3 = 0 := hxd
      have hA : (2 * (w 2 + w 3) * (w 1 + w 3)) * x 0 = 0 := by
        linear_combination (-(w 0 + w 3)) * e0 + (w 2 + w 3) * e2 + (w 1 + w 3) * e1
          + ((w 0 + w 3) * (w 1 + w 2) - (w 2 + w 3) * (w 0 + w 1) - (w 1 + w 3) * (w 0 + w 2)) * hd
      have xa : x 0 = 0 :=
        (mul_eq_zero.mp hA).resolve_left (mul_ne_zero (mul_ne_zero h2 PAB) PAC)
      have hB : (w 0 + w 3) * x 1 = 0 := by
        linear_combination e2 - (w 1 + w 3) * xa - (w 0 + w 1) * hd
      have hC : (w 0 + w 3) * x 2 = 0 := by
        linear_combination e1 - (w 2 + w 3) * xa - (w 0 + w 2) * hd
      have xb : x 1 = 0 := (mul_eq_zero.mp hB).resolve_left PBC
      have xc : x 2 = 0 := (mul_eq_zero.mp hC).resolve_left PBC
      funext k
      fin_cases k
      · exact xa
      · exact xb
      · exact xc
      · exact hd
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using this

/-- For `w = (1, 1, -1, 0)` the matrix `Mw w` is invertible. -/
theorem ker_Mw_star (h2 : (2 : F) ≠ 0) :
    finrank F (LinearMap.ker (Mw (![1, 1, -1, 0] : Fin 4 → F)).mulVecLin) = 0 := by
  have hbot : LinearMap.ker (Mw (![1, 1, -1, 0] : Fin 4 → F)).mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hx' : Mw (![1, 1, -1, 0] : Fin 4 → F) *ᵥ x = 0 := hx
    rw [Mw_mulVec] at hx'
    have e0 := congrFun hx' 0
    have e1 := congrFun hx' 1
    have e2 := congrFun hx' 2
    have e3 := congrFun hx' 3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply]
      at e0 e1 e2 e3
    have x2' : (2 : F) * x 2 = 0 := by linear_combination e3
    have x2 : x 2 = 0 := (mul_eq_zero.mp x2').resolve_left h2
    have x1 : x 1 = 0 := by linear_combination x2 - e0
    have x0 : x 0 = 0 := by linear_combination x2 - e1
    have x3' : (2 : F) * x 3 = 0 := by linear_combination e2 - x0 - x1
    have x3 : x 3 = 0 := (mul_eq_zero.mp x3').resolve_left h2
    funext k
    fin_cases k
    · exact x0
    · exact x1
    · exact x2
    · exact x3
  rw [hbot]
  simp

/-- The linear form `w ↦ w_a + w_d`. -/
def pairForm (a d : Fin 4) : (Fin 4 → F) →ₗ[F] F :=
  (LinearMap.proj a : (Fin 4 → F) →ₗ[F] F) + LinearMap.proj d

theorem pairForm_apply (a d : Fin 4) (w : Fin 4 → F) : pairForm a d w = w a + w d := rfl

/-- Two different pair sums cut out a subspace of dimension at most two. -/
theorem finrank_le_two_of_pairForms (X : Submodule F (Fin 4 → F)) (a b c d i j : Fin 4)
    (hi : pairForm a b (Pi.single i (1 : F)) = 1 ∧ pairForm c d (Pi.single i (1 : F)) = 0)
    (hj : pairForm a b (Pi.single j (1 : F)) = 0 ∧ pairForm c d (Pi.single j (1 : F)) = 1)
    (hX : ∀ w ∈ X, pairForm a b w = 0 ∧ pairForm c d w = 0) : finrank F X ≤ 2 := by
  let g : (Fin 4 → F) →ₗ[F] F × F := (pairForm a b).prod (pairForm c d)
  have hsurj : LinearMap.range g = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨s, t⟩ -
    refine ⟨s • Pi.single i (1 : F) + t • Pi.single j (1 : F), ?_⟩
    show (pairForm a b _, pairForm c d _) = (s, t)
    refine Prod.ext ?_ ?_ <;>
      simp only [map_add, map_smul, hi.1, hi.2, hj.1, hj.2,
        smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  have r1 := LinearMap.finrank_range_add_finrank_ker g
  rw [hsurj, finrank_top] at r1
  have r2 : finrank F (F × F) = 2 := by simp
  have r3 : finrank F (Fin 4 → F) = 4 := by simp
  have hle : X ≤ LinearMap.ker g := by
    intro w hw
    rw [LinearMap.mem_ker]
    exact Prod.ext (hX w hw).1 (hX w hw).2
  have r4 := Submodule.finrank_mono hle
  omega

/-- In a subspace of dimension at least 3 there are `w` and `d` with `w_x + w_d ≠ 0` for all
`x ≠ d`. -/
theorem exists_pairs_ne [Infinite F] (X : Submodule F (Fin 4 → F)) (h3 : 3 ≤ finrank F X) :
    ∃ w ∈ X, ∃ d : Fin 4, ∀ x, x ≠ d → w x + w d ≠ 0 := by
  classical
  by_cases hA : ∀ x ∈ (Finset.univ.filter fun x : Fin 4 => x ≠ 3), ∃ w ∈ X, pairForm x 3 w ≠ 0
  · obtain ⟨w, hwX, hw⟩ := exists_avoid X _ (fun x => pairForm (F := F) x 3) hA
    exact ⟨w, hwX, 3, fun x hx => hw x (by simp [hx])⟩
  · push Not at hA
    obtain ⟨x, hx, hxX⟩ := hA
    have hx3 : x ≠ 3 := (Finset.mem_filter.mp hx).2
    obtain ⟨d, hdx, hd3⟩ : ∃ d : Fin 4, d ≠ x ∧ d ≠ 3 := by
      have hall : ∀ x : Fin 4, ∃ d : Fin 4, d ≠ x ∧ d ≠ 3 := by decide
      exact hall x
    by_cases hB : ∀ y ∈ (Finset.univ.filter fun y : Fin 4 => y ≠ d), ∃ w ∈ X, pairForm y d w ≠ 0
    · obtain ⟨w, hwX, hw⟩ := exists_avoid X _ (fun y => pairForm (F := F) y d) hB
      exact ⟨w, hwX, d, fun y hy => hw y (by simp [hy])⟩
    · exfalso
      push Not at hB
      obtain ⟨y, hy, hyX⟩ := hB
      have hyd : y ≠ d := (Finset.mem_filter.mp hy).2
      have key : ∃ i : Fin 4,
          pairForm x 3 (Pi.single i (1 : F)) = 1 ∧ pairForm y d (Pi.single i (1 : F)) = 0 := by
        by_cases hy3 : y = 3
        · refine ⟨x, ?_, ?_⟩
          · simp [pairForm_apply, Pi.single_apply, hx3.symm]
          · simp [pairForm_apply, Pi.single_apply, hy3, hx3.symm, hdx]
        · refine ⟨3, ?_, ?_⟩
          · simp [pairForm_apply, Pi.single_apply, hx3]
          · simp [pairForm_apply, Pi.single_apply, hy3, hd3]
      obtain ⟨i, hi⟩ := key
      have hj : pairForm x 3 (Pi.single d (1 : F)) = 0 ∧
          pairForm y d (Pi.single d (1 : F)) = 1 := by
        refine ⟨?_, ?_⟩
        · simp [pairForm_apply, Pi.single_apply, hdx.symm, hd3.symm]
        · simp [pairForm_apply, Pi.single_apply, hyd]
      have := finrank_le_two_of_pairForms X x 3 y d i d hi hj
        (fun w hw => ⟨hxX w hw, hyX w hw⟩)
      omega

/-- The key case: the third factor has dimension at least 3. -/
theorem no_T34_core [Infinite F] (h2 : (2 : F) ≠ 0) (U0 U1 U2 : Submodule F (Fin 4 → F))
    (hsum : 9 ≤ finrank F U0 + finrank F U1 + finrank F U2) (h3 : 3 ≤ finrank F U2)
    (hT : ∀ u ∈ U0, ∀ v ∈ U1, ∀ w ∈ U2, T34 u v w = 0) : False := by
  have hker : ∀ w ∈ U2, finrank F U0 + finrank F U1
      ≤ 4 + finrank F (LinearMap.ker (Mw w).mulVecLin) := by
    intro w hw
    have := finrank_add_le_of_orth (Mw w).mulVecLin U0 U1
      (fun u hu v hv => by rw [← T34_eq_dot]; exact hT u hu v hv w hw)
    simpa using this
  have hle : finrank F U2 ≤ 4 := by
    have := Submodule.finrank_le U2
    simpa using this
  by_cases h4 : finrank F U2 = 4
  · have htop : U2 = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [h4]; simp)
    have := hker (![1, 1, -1, 0] : Fin 4 → F) (by rw [htop]; trivial)
    rw [ker_Mw_star h2] at this
    omega
  · obtain ⟨w, hwX, d, hw⟩ := exists_pairs_ne U2 h3
    have h1 := hker w hwX
    have h5 := ker_Mw_le_one h2 w d hw
    omega

/-- `T34` does not vanish on a product of three subspaces of total codimension at most 3. -/
theorem no_T34_prod [Infinite F] (h2 : (2 : F) ≠ 0) (U0 U1 U2 : Submodule F (Fin 4 → F))
    (hsum : 9 ≤ finrank F U0 + finrank F U1 + finrank F U2)
    (hT : ∀ u ∈ U0, ∀ v ∈ U1, ∀ w ∈ U2, T34 u v w = 0) : False := by
  have l0 : finrank F U0 ≤ 4 := by simpa using Submodule.finrank_le U0
  have l1 : finrank F U1 ≤ 4 := by simpa using Submodule.finrank_le U1
  have l2 : finrank F U2 ≤ 4 := by simpa using Submodule.finrank_le U2
  by_cases c2 : 3 ≤ finrank F U2
  · exact no_T34_core h2 U0 U1 U2 hsum c2 hT
  by_cases c1 : 3 ≤ finrank F U1
  · exact no_T34_core h2 U0 U2 U1 (by omega) c1
      (fun u hu w hw v hv => by rw [T34_swap23]; exact hT u hu v hv w hw)
  · exact no_T34_core h2 U1 U2 U0 (by omega) (by omega)
      (fun v hv w hw u hu => by rw [T34_rot]; exact hT u hu v hv w hw)

/-- **`T34` does not vanish on a subspace of codimension at most 3.** -/
theorem no_codim3_T34 [Infinite F] (h2 : (2 : F) ≠ 0)
    (Y : Submodule F ((Fin 4 → F) × (Fin 4 → F) × (Fin 4 → F))) (hdim : 9 ≤ finrank F Y)
    (hY : ∀ y ∈ Y, T34 y.1 y.2.1 y.2.2 = 0) : False := by
  let U0 := Y.comap (LinearMap.inl F (Fin 4 → F) ((Fin 4 → F) × (Fin 4 → F)))
  let Y12 := Y.map (LinearMap.snd F (Fin 4 → F) ((Fin 4 → F) × (Fin 4 → F)))
  let U1 := Y12.comap (LinearMap.inl F (Fin 4 → F) (Fin 4 → F))
  let U2 := Y12.map (LinearMap.snd F (Fin 4 → F) (Fin 4 → F))
  have s1 : finrank F Y ≤ finrank F U0 + finrank F Y12 := finrank_le_comap_add_map Y
  have s2 : finrank F Y12 ≤ finrank F U1 + finrank F U2 := finrank_le_comap_add_map Y12
  apply no_T34_prod h2 U0 U1 U2 (by omega)
  intro u hu v hv w hw
  obtain ⟨⟨v'', w'⟩, ⟨⟨u'', vw⟩, hy0, hvw⟩, hw'⟩ := hw
  have hw'' : w' = w := hw'
  have hvw' : vw = (v'', w') := hvw
  subst hw'' hvw'
  obtain ⟨⟨u', vz⟩, hy1, hvz⟩ := hv
  have hvz' : vz = (v, 0) := hvz
  subst hvz'
  have hy2 : ((u, (0, 0)) : (Fin 4 → F) × (Fin 4 → F) × (Fin 4 → F)) ∈ Y := hu
  have a00 := hY _ hy0
  have a10 := hY _ (Y.add_mem hy0 hy1)
  have a01 := hY _ (Y.add_mem hy0 hy2)
  have a11 := hY _ (Y.add_mem (Y.add_mem hy0 hy1) hy2)
  simp only [Prod.fst_add, Prod.snd_add, add_zero] at a00 a10 a01 a11
  have := T34_polar u'' u' u v'' v w'
  rw [a00, a10, a01, a11] at this
  simpa using this.symm

/-! ### The form `D3` -/

/-- `D3 x = x₀ x₁ x₂ + x₃ x₄ x₅ + x₆ x₇ x₈`. -/
def D3 (x : Fin 9 → F) : F := x 0 * x 1 * x 2 + x 3 * x 4 * x 5 + x 6 * x 7 * x 8

/-- `D3` does not vanish on a subspace of codimension at most 1. -/
theorem no_hyperplane_D3 (Y : Submodule F (Fin 9 → F)) (hdim : 8 ≤ finrank F Y)
    (hY : ∀ x ∈ Y, D3 x = 0) : False := by
  by_cases hall : ∀ i : Fin 9, (Pi.single i (1 : F) : Fin 9 → F) ∈ Y
  · have hmem : (Pi.single 0 (1 : F) + Pi.single 1 (1 : F) + Pi.single 2 (1 : F) : Fin 9 → F) ∈ Y :=
      Y.add_mem (Y.add_mem (hall 0) (hall 1)) (hall 2)
    have := hY _ hmem
    simp [D3, Pi.single_apply] at this
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    have hlt : Y < Y ⊔ Submodule.span F {(Pi.single i (1 : F) : Fin 9 → F)} := by
      refine lt_of_le_of_ne le_sup_left fun h => hi ?_
      rw [h]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    have f1 := Submodule.finrank_lt_finrank_of_lt hlt
    have f2 := Submodule.finrank_le (Y ⊔ Submodule.span F {(Pi.single i (1 : F) : Fin 9 → F)})
    have f3 : finrank F (Fin 9 → F) = 9 := by simp
    have htop : Y ⊔ Submodule.span F {(Pi.single i (1 : F) : Fin 9 → F)} = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by omega)
    let a : Fin 9 → F := fun k => if i.val < 3 then (if 3 ≤ k.val ∧ k.val < 6 then 1 else 0)
      else (if k.val < 3 then 1 else 0)
    have ha : a ∈ Y ⊔ Submodule.span F {(Pi.single i (1 : F) : Fin 9 → F)} := by
      rw [htop]; trivial
    obtain ⟨y, hyY, x, hx, hsum⟩ := Submodule.mem_sup.mp ha
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hy : y = a - s • Pi.single i (1 : F) := by rw [← hsum]; abel
    have h0 := hY y hyY
    rw [hy] at h0
    revert h0
    fin_cases i <;> simp [D3, a, Pi.single_apply]

end PermN

end
