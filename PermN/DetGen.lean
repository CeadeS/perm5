import PermN.Det4

/-!
# `sdc(det_n) ≥ min(8 n - 12, 6 n) + 1`

Every symmetric determinantal representation of the `n × n` determinant (`n ≥ 3`) over an
infinite field with `2 ≠ 0` has size at least `min(8 n - 12, 6 n) + 1`; this is `6 n + 1` for
`n ≥ 6`, `29` for `n = 5`, `21` for `n = 4` and `13` for `n = 3`.

Proof.  Write `n = r + 3`.  In the symmetric Schur normal form (`c = M b`, `D M = M Dᵀ`) fix
`z ∈ K = ker b` and put `A = D(z)ᵀ`.  Then `⟪Aⁱ b y, Aʲ b y'⟫_M = b(y) Dⁱ⁺ʲ c(y')`, which
vanishes for `i + j ≤ r` and is the Hessian of `det` at `z` for `i + j = r + 1`.  Let `W_j`
be the span of the `Aⁱ U`, `i ≤ j`, where `U = range b`.
* `U ⊥ W_r`, so `dim U + dim W_r ≤ h`.
* If the Hessian of `det` at `z` has a nonsingular `4 × 4` minor, then for every `1 ≤ j ≤ r`
  four of the vectors `Aʲ b(x)` are independent modulo `W_{j-1}`: applying `A^{r+1-j}` lands in
  `W_r ⊥ U`, and pairing with `U` gives the Hessian.  So `dim W_r ≥ dim U + 4 r`.
* Case A: the pivots of `K` contain a matching of size `n - 2`.  Torus degeneration gives such
  a `z ∈ K`, and `dim K ≤ n (n - 2)`, so `dim U ≥ 2 n` and `h ≥ 4 n + 4 r = 8 n - 12`.
* Case B: otherwise `dim K ≤ n (n - 3)`, so `dim U ≥ 3 n` and `h ≥ 2 dim U ≥ 6 n`.
-/

open Matrix Module Polynomial

set_option linter.unusedSectionVars false

namespace PermN.DetGen

open PermN PermN.Det4

/-! ### The Hessian of `det` at `diag(1, …, 1, 0, 0)` -/

section Block

variable {F : Type*} [Field F] (r : ℕ)

/-- `diag(1, …, 1, W)` with `r + 1` ones. -/
def MWn (W : Matrix (Fin 2) (Fin 2) F) : Mn (r + 1 + 2) F :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (fromBlocks (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) F) 0 0 W)

theorem det_MWn (W : Matrix (Fin 2) (Fin 2) F) : (MWn r W).det = W.det := by
  rw [MWn, det_reindex_self, det_fromBlocks_zero₂₁, det_one, one_mul]

/-- The cells of the lower right `2 × 2` block. -/
def cbn (p : Fin 2 × Fin 2) : Cell (r + 1 + 2) := (Fin.natAdd (r + 1) p.1, Fin.natAdd (r + 1) p.2)

theorem E_cbn (p : Fin 2 × Fin 2) :
    (E (cbn r p) : Mn (r + 1 + 2) F)
      = Matrix.reindex finSumFinEquiv finSumFinEquiv
          (fromBlocks (0 : Matrix (Fin (r + 1)) (Fin (r + 1)) F) 0 0
            (Matrix.single p.1 p.2 1)) := by
  ext i j
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
    refine Fin.addCases (fun b => ?_) (fun b => ?_) j <;>
    simp [E_apply, cbn, Matrix.single_apply, Fin.ext_iff] <;> omega

theorem MWn_add_E (W : Matrix (Fin 2) (Fin 2) F) (p : Fin 2 × Fin 2) :
    MWn r W + E (cbn r p) = MWn r (W + Matrix.single p.1 p.2 1) := by
  rw [E_cbn, MWn, MWn]
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply]
  rw [← Matrix.add_apply, fromBlocks_add]
  simp

theorem Ind_eq_MWn : (Ind F (Pdiag (n := r + 1 + 2) (r + 1)) : Mn (r + 1 + 2) F) = MWn r 0 := by
  ext i j
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
    refine Fin.addCases (fun b => ?_) (fun b => ?_) j <;>
    simp [Ind, Pdiag, MWn, Matrix.one_apply, Fin.ext_iff] <;>
    (have ha := a.isLt; have hb := b.isLt; first | omega | (split_ifs <;> first | rfl | omega))

theorem hess_val_n (p q : Fin 2 × Fin 2) :
    Δ (cbn r p) (Δ (cbn r q) (det : Mn (r + 1 + 2) F → F)) (Ind F (Pdiag (r + 1)))
      = (Matrix.single p.1 p.2 (1 : F) + Matrix.single q.1 q.2 1).det := by
  simp only [Δ, Ind_eq_MWn, MWn_add_E, det_MWn, zero_add]
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [det_fin_two]

theorem hdetn :
    (Matrix.of fun i j => Δ (cbn r (P2 i)) (Δ (cbn r (Q2 j)) (det : Mn (r + 1 + 2) F → F))
      (Ind F (Pdiag (r + 1)))).det ≠ 0 := by
  have hm : (Matrix.of fun i j => Δ (cbn r (P2 i)) (Δ (cbn r (Q2 j))
      (det : Mn (r + 1 + 2) F → F)) (Ind F (Pdiag (r + 1)))) = diagonal ![1, 1, -1, -1] := by
    ext i j
    rw [Matrix.of_apply, hess_val_n]
    fin_cases i <;> fin_cases j <;> simp [P2, Q2, det_fin_two]
  rw [hm, det_diagonal, Fin.prod_univ_four]
  norm_num

end Block

/-! ### Orthogonality for a nonsingular symmetric matrix -/

section Pair

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two subspaces orthogonal for `⟪x, y⟫ = x ⬝ M y`, `M` symmetric and nonsingular, have
dimensions with sum at most `|ι|`. -/
theorem pair_bound (h2 : (2 : F) ≠ 0) (M : Matrix ι ι F) (hM : Mᵀ = M)
    (hinj : Function.Injective M.mulVec) (U W : Submodule F (ι → F))
    (h : ∀ u ∈ U, ∀ w ∈ W, u ⬝ᵥ (M *ᵥ w) = 0) :
    finrank F U + finrank F W ≤ Fintype.card ι := by
  let g : (ι → F) →ₗ[F] (ι → F) × (ι → F) := LinearMap.prod LinearMap.id M.mulVecLin
  have hg : Function.Injective g := fun x y hxy => congrArg Prod.fst hxy
  have hU := LinearEquiv.finrank_eq (Submodule.equivMapOfInjective g hg U)
  have hW := LinearEquiv.finrank_eq (Submodule.equivMapOfInjective g hg W)
  have hsymm : ∀ x y : ι → F, x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := fun x y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]
  have := sym_pair_bound h2 M hM hinj (U.map g) (W.map g)
    (by rintro _ ⟨x, -, rfl⟩; rfl) (by rintro _ ⟨x, -, rfl⟩; rfl)
    (by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩
      show u ⬝ᵥ (M *ᵥ w) + w ⬝ᵥ (M *ᵥ u) = 0
      rw [hsymm w u, h u hu w hw, add_zero])
  omega

end Pair

/-! ### The Krylov chain -/

section Chain

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : Type*} [AddCommGroup V] [Module F V]
  (b : V →ₗ[F] (ι → F)) (A : Matrix ι ι F)

/-- `W j` is spanned by the `Aⁱ (range b)` with `i ≤ j`. -/
def W (j : ℕ) : Submodule F (ι → F) :=
  ⨆ (i : ℕ) (_ : i ≤ j), LinearMap.range ((A ^ i).mulVecLin ∘ₗ b)

theorem mem_W {i j : ℕ} (hij : i ≤ j) (y : V) : (A ^ i) *ᵥ b y ∈ W b A j :=
  (le_iSup₂ (f := fun (i : ℕ) (_ : i ≤ j) => LinearMap.range ((A ^ i).mulVecLin ∘ₗ b)) i hij)
    ⟨y, rfl⟩

theorem range_le_W (j : ℕ) : LinearMap.range b ≤ W b A j := by
  rintro _ ⟨y, rfl⟩
  simpa using mem_W b A (Nat.zero_le j) y

theorem W_mono {j j' : ℕ} (h : j ≤ j') : W b A j ≤ W b A j' :=
  iSup₂_le fun i hi => by
    rintro _ ⟨y, rfl⟩
    exact mem_W b A (hi.trans h) y

theorem map_W (m j : ℕ) : (W b A j).map (A ^ m).mulVecLin ≤ W b A (j + m) := by
  rw [W, Submodule.map_iSup]
  refine iSup_le fun i => ?_
  rw [Submodule.map_iSup]
  refine iSup_le fun hi => ?_
  rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
  have := mem_W b A (i := m + i) (j := j + m) (by omega) y
  simpa [mulVec_mulVec, pow_add] using this

/-- `W j` lies in any submodule containing all `Aⁱ b y`, `i ≤ j`. -/
theorem W_le {j : ℕ} (S : Submodule F (ι → F)) (h : ∀ i, i ≤ j → ∀ y, (A ^ i) *ᵥ b y ∈ S) :
    W b A j ≤ S :=
  iSup₂_le fun i hi => by
    rintro _ ⟨y, rfl⟩
    exact h i hi y

end Chain

/-! ### The main bound -/

section Main

variable {F : Type*} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `{x | ∀ y, b y ⬝ M x = 0}`. -/
def perpB {V : Type*} [AddCommGroup V] [Module F V] (b : V →ₗ[F] (ι → F)) (M : Matrix ι ι F) :
    Submodule F (ι → F) where
  carrier := {x | ∀ y, b y ⬝ᵥ (M *ᵥ x) = 0}
  add_mem' := by
    intro x x' hx hx' y
    simp [mulVec_add, dotProduct_add, hx y, hx' y]
  zero_mem' := by intro y; simp
  smul_mem' := by
    intro s x hx y
    simp [mulVec_smul, dotProduct_smul, hx y]

theorem pow_mul_M (D M : Matrix ι ι F) (hDM : D * M = M * Dᵀ) (k : ℕ) :
    D ^ k * M = M * Dᵀ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_assoc, hDM, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]

theorem card_ge_gen [Infinite F] (h2 : (2 : F) ≠ 0) (r : ℕ)
    (S : SchurDataV (det : Mn (r + 1 + 2) F → F) (r + 1 + 2) ι) (M : Matrix ι ι F)
    (hM : Mᵀ = M) (hinj : Function.Injective M.mulVec) (hcM : ∀ y, S.c y = M *ᵥ S.b y)
    (hDM : ∀ z, S.D z * M = M * (S.D z)ᵀ) :
    min (8 * r + 12) (6 * r + 18) ≤ Fintype.card ι := by
  have htop : ∀ y : Mn (r + 1 + 2) F, tri (S.b y) (S.D y ^ (r + 1)) (S.c y) = y.det := fun y => S.htop y
  set K : Submodule F (Mn (r + 1 + 2) F) := LinearMap.ker S.b ⊓ LinearMap.ker S.c with hK
  have hKb : ∀ z ∈ K, S.b z = 0 := fun z hz => LinearMap.mem_ker.mp hz.1
  have hKc : ∀ z ∈ K, S.c z = 0 := fun z hz => LinearMap.mem_ker.mp hz.2
  -- `tri (b y) (D z ^ k) (c y')` is symmetric in `y, y'`
  have hsym : ∀ z k (y y' : Mn (r + 1 + 2) F),
      tri (S.b y) (S.D z ^ k) (S.c y') = tri (S.b y') (S.D z ^ k) (S.c y) := by
    intro z k y y'
    have hN : (S.D z ^ k * M)ᵀ = S.D z ^ k * M := by
      rw [Matrix.transpose_mul, hM, Matrix.transpose_pow, ← pow_mul_M _ _ (hDM z)]
    simp only [tri, hcM, mulVec_mulVec]
    rw [dotProduct_mulVec, ← mulVec_transpose, hN, dotProduct_comm]
  -- the low coefficients vanish on `K`
  have hlow0 : ∀ z ∈ K, ∀ k, k ≤ r → ∀ y y' : Mn (r + 1 + 2) F, tri (S.b y) (S.D z ^ k) (S.c y') = 0 := by
    intro z hz k hk y y'
    have e := pol_gen S.b S.c S.D (hKb z hz) (hKc z hz) (r := r)
      (fun k hk y => S.hlow k (by omega) y) k hk y y'
    rw [hsym z k y' y] at e
    have : (2 : F) * tri (S.b y) (S.D z ^ k) (S.c y') = 0 := by linear_combination e
    exact (mul_eq_zero.mp this).resolve_left h2
  -- the pairing of the Krylov vectors
  have hkey : ∀ z i j (y y' : Mn (r + 1 + 2) F),
      ((S.D z)ᵀ ^ i *ᵥ S.b y) ⬝ᵥ (M *ᵥ ((S.D z)ᵀ ^ j *ᵥ S.b y'))
        = tri (S.b y) (S.D z ^ (i + j)) (S.c y') := by
    intro z i j y y'
    rw [tri, hcM, ← vecMul_transpose, ← dotProduct_mulVec]
    simp only [mulVec_mulVec]
    congr 2
    simp only [Matrix.transpose_pow, Matrix.transpose_transpose]
    rw [← pow_mul_M _ _ (hDM z) j, ← Matrix.mul_assoc, ← pow_add]
  -- dimensions
  have hV : finrank F (Mn (r + 1 + 2) F) = (r + 1 + 2) * (r + 1 + 2) := by simp [Module.finrank_matrix]
  have hKker : K = LinearMap.ker S.b := by
    refine inf_eq_left.mpr fun z hz => ?_
    rw [LinearMap.mem_ker] at hz ⊢
    rw [hcM, hz, mulVec_zero]
  have hrn := LinearMap.finrank_range_add_finrank_ker S.b
  rw [← hKker, hV] at hrn
  -- `U ⊥ W_r` for `z ∈ K`
  have hperp : ∀ z ∈ K, W S.b (S.D z)ᵀ r ≤ perpB S.b M := fun z hz =>
    W_le _ _ _ fun i hi y' y => by
      have := hkey z 0 i y y'
      rw [pow_zero, one_mulVec, zero_add] at this
      rw [this]
      exact hlow0 z hz i hi y y'
  have hUW : ∀ z ∈ K, finrank F (LinearMap.range S.b) + finrank F (W S.b (S.D z)ᵀ r)
      ≤ Fintype.card ι := fun z hz =>
    pair_bound h2 M hM hinj _ _ fun _ ⟨y, hy⟩ w hw => by
      rw [← hy]; exact hperp z hz hw y
  by_cases hcard : (r + 1 - 1) * (r + 1 + 2) < (pivots K).card
  · -- Case A
    obtain ⟨ρ, γ, hemb⟩ := emb_diag (pivots K) (r + 1) (by omega) hcard
    obtain ⟨z, hz, hdz⟩ := pattern_minor_det K (Pdiag (r + 1)) ρ γ hemb
      (fun i => cbn r (P2 i)) (fun j => cbn r (Q2 j)) (hdetn r)
    have hKdim : finrank F K ≤ (r + 1 + 2 - 2) * (r + 1 + 2) :=
      PermN.DetN.finrank_le_of_grad_zero (by omega) K (fun w hw p =>
        PermN.DetN.grad_zero_det S.b S.c S.D (hKb w hw) (hKc w hw) (r := r) htop p)
    set A := (S.D z)ᵀ with hA
    set xP : Fin 4 → Mn (r + 1 + 2) F := fun i => E (ρ (cbn r (P2 i)).1, γ (cbn r (P2 i)).2) with hxP
    set xQ : Fin 4 → Mn (r + 1 + 2) F := fun j => E (ρ (cbn r (Q2 j)).1, γ (cbn r (Q2 j)).2) with hxQ
    -- independence modulo `W_{j-1}`
    have hind : ∀ j, 1 ≤ j → j ≤ r → ∀ lam : Fin 4 → F,
        (A ^ j) *ᵥ S.b (∑ k, lam k • xQ k) ∈ W S.b A (j - 1) → lam = 0 := by
      intro j hj1 hjr lam hmem
      have hmem' : (A ^ (r + 1)) *ᵥ S.b (∑ k, lam k • xQ k) ∈ W S.b A r := by
        have := map_W S.b A (r + 1 - j) (j - 1) (Submodule.mem_map_of_mem hmem)
        rw [show j - 1 + (r + 1 - j) = r by omega] at this
        simpa [mulVec_mulVec, ← pow_add, show r + 1 - j + j = r + 1 by omega] using this
      apply Matrix.eq_zero_of_mulVec_eq_zero hdz
      funext i
      have e := hperp z hz hmem' (xP i)
      rw [show S.b (xP i) = (A ^ 0) *ᵥ S.b (xP i) by simp, hkey z 0 (r + 1), zero_add] at e
      simp only [map_sum, map_smul, tri_sum_right] at e
      simp only [mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      have hterm : ∀ k, Δ (ρ (cbn r (P2 i)).1, γ (cbn r (P2 i)).2)
          (Δ (ρ (cbn r (Q2 k)).1, γ (cbn r (Q2 k)).2) (det : Mn (r + 1 + 2) F → F)) z * lam k
          = 2 * (lam k * tri (S.b (xP i)) (S.D z ^ (r + 1)) (S.c (xQ k))) := by
        intro k
        rw [hess_det S.b S.c S.D (hKb z hz) (hKc z hz) htop, hsym z (r + 1) _ (xP i)]
        ring
      rw [Finset.sum_congr rfl (fun k _ => hterm k), ← Finset.mul_sum, e, mul_zero]
    -- the chain grows by `4` at each step
    have hstep : ∀ j, 1 ≤ j → j ≤ r →
        finrank F (W S.b A (j - 1)) + 4 ≤ finrank F (W S.b A j) := by
      intro j hj1 hjr
      set v : Fin 4 → ι → F := fun k => (A ^ j) *ᵥ S.b (xQ k) with hv
      have hcomb : ∀ lam : Fin 4 → F, ∑ k, lam k • v k = (A ^ j) *ᵥ S.b (∑ k, lam k • xQ k) := by
        intro lam
        simp [hv, map_sum, map_smul, mulVec_sum, mulVec_smul]
      have hli : LinearIndependent F v := by
        rw [Fintype.linearIndependent_iff]
        intro lam hlam
        have := hind j hj1 hjr lam (by rw [← hcomb, hlam]; exact Submodule.zero_mem _)
        intro k; rw [this]; rfl
      have hdisj : W S.b A (j - 1) ⊓ Submodule.span F (Set.range v) = ⊥ := by
        rw [eq_bot_iff]
        rintro x ⟨hx1, hx2⟩
        obtain ⟨lam, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hx2
        rw [hcomb] at hx1 ⊢
        rw [hind j hj1 hjr lam hx1]
        simp
      have hsup : W S.b A (j - 1) ⊔ Submodule.span F (Set.range v) ≤ W S.b A j :=
        sup_le (W_mono _ _ (by omega)) (Submodule.span_le.mpr (by
          rintro _ ⟨k, rfl⟩
          exact mem_W S.b A le_rfl _))
      have e1 := Submodule.finrank_sup_add_finrank_inf_eq (W S.b A (j - 1))
        (Submodule.span F (Set.range v))
      rw [hdisj, finrank_bot, finrank_span_eq_card hli, Fintype.card_fin] at e1
      have e2 := Submodule.finrank_mono hsup
      omega
    have hchain : ∀ j, j ≤ r → finrank F (LinearMap.range S.b) + 4 * j ≤ finrank F (W S.b A j) := by
      intro j
      induction j with
      | zero => intro _; simpa using Submodule.finrank_mono (range_le_W S.b A 0)
      | succ j ih =>
        intro hj
        have := hstep (j + 1) (by omega) hj
        have e : finrank F (W S.b A (j + 1 - 1)) = finrank F (W S.b A j) := rfl
        have := ih (by omega)
        omega
    have h1 := hchain r le_rfl
    have h2' := hUW z hz
    have e : r + 1 + 2 - 2 = r + 1 := by omega
    rw [e] at hKdim
    have : min (8 * r + 12) (6 * r + 18) ≤ 8 * r + 12 := min_le_left _ _
    nlinarith
  · -- Case B
    push Not at hcard
    have hKdim := (finrank_le_card_pivots K).trans hcard
    have hiso := pair_bound h2 M hM hinj (LinearMap.range S.b) (LinearMap.range S.b)
      (fun _ ⟨y, hy⟩ _ ⟨y', hy'⟩ => by
        rw [← hy, ← hy']
        have := hkey 0 0 0 y y'
        simp only [pow_zero, one_mulVec, zero_add] at this
        rw [this]
        exact hlow0 0 (Submodule.zero_mem _) 0 (Nat.zero_le _) y y')
    have : min (8 * r + 12) (6 * r + 18) ≤ 6 * r + 18 := min_le_right _ _
    rw [show r + 1 - 1 = r by omega] at hKdim
    nlinarith

/-- **Regular symmetric representations of `det_n`, `n ≥ 3`, have size at least
`min(8 n - 12, 6 n) + 1`.** -/
theorem rsdc_det_ge_gen [Infinite F] (h2 : (2 : F) ≠ 0) {n : ℕ} (hn : 3 ≤ n) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : Mn n F →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ X, (A₁ X)ᵀ = A₁ X)
    (hdet : ∀ X, (A₀ + A₁ X).det = X.det) (hreg : A₀.rank + 1 = m) :
    min (8 * n - 12) (6 * n) + 1 ≤ m := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 + 2 := ⟨n - 3, by omega⟩
  obtain ⟨ι, _, _, hcard, S, M, hM, hinj, hcM, hDM⟩ :=
    symm_schur_normal_form (V := Mn (r + 1 + 2) F) (d := r + 1 + 2) h2 (by omega)
      (det : Mn (r + 1 + 2) F → F)
      (fun t X => by rw [det_smul, Fintype.card_fin]) A₀ A₁ hsym₀ hsym₁ hdet hreg
  have := card_ge_gen h2 r S M hM hinj hcM hDM
  have e1 : 8 * (r + 1 + 2) - 12 = 8 * r + 12 := by omega
  have e2 : 6 * (r + 1 + 2) = 6 * r + 18 := by omega
  rw [e1, e2]
  omega

/-- **`sdc(det_n) ≥ min(8 n - 12, 6 n) + 1`** for `n ≥ 3`: every symmetric determinantal
representation of `det_n` over an infinite field with `2 ≠ 0` has at least this size.  This is
`6 n + 1` for `n ≥ 6`. -/
theorem sdc_det_ge_gen [Infinite F] (h2 : (2 : F) ≠ 0) {n : ℕ} (hn : 3 ≤ n) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : Mn n F →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ X, (A₁ X)ᵀ = A₁ X)
    (hdet : ∀ X, (A₀ + A₁ X).det = X.det) : min (8 * n - 12) (6 * n) + 1 ≤ m :=
  rsdc_det_ge_gen h2 hn A₀ A₁ hsym₀ hsym₁ hdet
    (PermN.DetN.regular_of_symm_rep h2 (by omega) A₀ A₁ hsym₀ hsym₁ hdet)

/-- For `n ≥ 6` the bound is `6 n + 1`. -/
theorem sdc_det_ge_six [Infinite F] (h2 : (2 : F) ≠ 0) {n : ℕ} (hn : 6 ≤ n) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : Mn n F →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ X, (A₁ X)ᵀ = A₁ X)
    (hdet : ∀ X, (A₀ + A₁ X).det = X.det) : 6 * n + 1 ≤ m := by
  have := sdc_det_ge_gen h2 (by omega) A₀ A₁ hsym₀ hsym₁ hdet
  have : min (8 * n - 12) (6 * n) = 6 * n := min_eq_right (by omega)
  omega

end Main

end PermN.DetGen
