/-
Schur normal form (Lemma 2): a regular determinantal representation of `permₙ`
of size `m` yields linear maps `b, c, D` with `h = m - 1`,
`b Dᵏ c = 0` for `k < n - 2` and `b Dⁿ⁻² c = permₙ`.
-/
import PermN.Basic

open Matrix Polynomial

namespace PermN

variable {F : Type*} [Field F]

/-- The Schur data attached to a regular determinantal representation of `permₙ`. -/
structure SchurData (n : ℕ) (F : Type*) [Field F] (ι : Type) [Fintype ι] [DecidableEq ι] where
  b : Mn n F →ₗ[F] (ι → F)
  c : Mn n F →ₗ[F] (ι → F)
  D : Mn n F →ₗ[F] Matrix ι ι F
  hlow : ∀ k, k + 2 < n → ∀ X, b X ⬝ᵥ ((D X) ^ k *ᵥ c X) = 0
  htop : ∀ X, b X ⬝ᵥ ((D X) ^ (n - 2) *ᵥ c X) = X.permanent

/-- Rank normal form of a corank-one matrix. -/
theorem exists_normal_form {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) F) (h : A₀.rank + 1 = m) :
    ∃ (P Q : Matrix (Fin m) (Fin m) F) (i₀ : Fin m), P.det ≠ 0 ∧ Q.det ≠ 0 ∧
      P * A₀ * Q = diagonal (fun i => if i = i₀ then 0 else 1) := by
  classical
  obtain ⟨L, L', d, hd⟩ := Matrix.Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal A₀
  have hP0 : (L.map TransvectionStruct.toMatrix).prod.det = 1 :=
    TransvectionStruct.det_toMatrix_prod L
  have hQ0 : (L'.map TransvectionStruct.toMatrix).prod.det = 1 :=
    TransvectionStruct.det_toMatrix_prod L'
  set P0 := (L.map TransvectionStruct.toMatrix).prod with hP0def
  set Q0 := (L'.map TransvectionStruct.toMatrix).prod with hQ0def
  have hrank : (diagonal d).rank = A₀.rank := by
    rw [← hd, rank_mul_eq_left_of_isUnit_det _ _ (by rw [hQ0]; exact isUnit_one),
      rank_mul_eq_right_of_isUnit_det _ _ (by rw [hP0]; exact isUnit_one)]
  rw [rank_diagonal] at hrank
  have hcard : Fintype.card {i // d i = 0} = 1 := by
    have h1 := Fintype.card_subtype_compl (fun i => d i = 0)
    have h2 : Fintype.card {i // d i = 0} ≤ Fintype.card (Fin m) := Fintype.card_subtype_le _
    simp only [Fintype.card_fin] at h1 h2
    have h3 : Fintype.card {i // ¬d i = 0} = A₀.rank := by
      rw [← hrank]
    omega
  obtain ⟨⟨i₀, hi₀⟩, huniq⟩ := Fintype.card_eq_one_iff.mp hcard
  have hne : ∀ i, i ≠ i₀ → d i ≠ 0 := fun i hi h0 =>
    hi (congrArg Subtype.val (huniq ⟨i, h0⟩))
  refine ⟨diagonal (fun i => if i = i₀ then 1 else (d i)⁻¹) * P0, Q0, i₀, ?_, ?_, ?_⟩
  · rw [det_mul, hP0, mul_one, det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    split_ifs with hi
    · exact one_ne_zero
    · exact inv_ne_zero (hne i hi)
  · rw [hQ0]; exact one_ne_zero
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc P0, hd, diagonal_mul_diagonal]
    congr 1
    funext i
    split_ifs with hi
    · subst hi; simp [hi₀]
    · exact inv_mul_cancel₀ (hne i hi)

/-- Division-free Schur complement formula for a `1×1` top-left block. -/
theorem det_fromBlocks_mul_det {o ι R : Type*} [CommRing R] [Fintype o] [DecidableEq o]
    [Unique o] [Fintype ι] [DecidableEq ι]
    (A : Matrix o o R) (B : Matrix o ι R) (C : Matrix ι o R) (M : Matrix ι ι R) :
    (fromBlocks A B C M).det * M.det = (M.det • A - B * adjugate M * C).det * M.det := by
  have key : fromBlocks A B C M *
      fromBlocks (M.det • (1 : Matrix o o R)) 0 (-(adjugate M * C)) 1
      = fromBlocks (M.det • A - B * adjugate M * C) B 0 M := by
    rw [fromBlocks_multiply]
    congr 1
    · simp [Matrix.mul_assoc, sub_eq_add_neg]
    · simp
    · rw [Matrix.mul_neg, ← Matrix.mul_assoc, mul_adjugate]
      simp
    · simp
  have h := congrArg det key
  rw [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, mul_one, det_smul,
    det_one, mul_one, Fintype.card_unique, pow_one] at h
  exact h

theorem eval_det' {ι : Type*} [Fintype ι] [DecidableEq ι] (t : F) (M : Matrix ι ι F[X]) :
    eval t M.det = (M.map (eval t)).det := by
  have := RingHom.map_det (evalRingHom t) M
  simpa using this

/-- Coefficient comparison in the Schur complement expansion (degree `N + 1`). -/
theorem schur_core {o ι : Type*} [Fintype o] [DecidableEq o] [Unique o] [Fintype ι]
    [DecidableEq ι] [Infinite F] (N : ℕ)
    (A : Matrix o o F) (B : Matrix o ι F) (Cc : Matrix ι o F) (D : Matrix ι ι F) (π : F)
    (h : ∀ t : F, (fromBlocks (t • A) (-(t • B)) (t • Cc) (1 - t • D)).det = t ^ (N + 1) * π) :
    (∀ k, k + 1 < N → (B * D ^ k * Cc : Matrix o o F) default default = 0) ∧
    (1 ≤ N → (B * D ^ (N - 1) * Cc : Matrix o o F) default default = π) := by
  set Ax : Matrix o o F[X] := A.map C with hAx
  set Bx : Matrix o ι F[X] := B.map C with hBx
  set Cx : Matrix ι o F[X] := Cc.map C with hCx
  set Dx : Matrix ι ι F[X] := D.map C with hDx
  set Mx : Matrix ι ι F[X] := 1 - (X : F[X]) • Dx with hMx
  set blockX : Matrix (o ⊕ ι) (o ⊕ ι) F[X] :=
    fromBlocks ((X : F[X]) • Ax) (-((X : F[X]) • Bx)) ((X : F[X]) • Cx) Mx with hblockX
  have hMxmap : ∀ t : F, Mx.map (eval t) = 1 - t • D := by
    intro t
    ext i j
    by_cases hij : i = j <;> simp [hMx, hDx, hij] <;> ring
  have h1 : blockX.det = X ^ (N + 1) * C π := by
    apply Polynomial.funext
    intro t
    have hmap : blockX.map (eval t) = fromBlocks (t • A) (-(t • B)) (t • Cc) (1 - t • D) := by
      rw [hblockX, fromBlocks_map, hMxmap]
      congr 1 <;> (ext i j; simp [hAx, hBx, hCx]; ring)
    rw [eval_det', hmap, h t, eval_mul, eval_pow, eval_X, eval_C]
  set Pp : F[X] := Mx.det with hPp
  have hP0 : Pp.eval 0 = 1 := by
    rw [hPp, eval_det', hMxmap]
    simp
  have hPne : Pp ≠ 0 := by
    intro h0
    rw [h0] at hP0
    simp at hP0
  set Aj : Matrix ι ι F[X] := adjugate Mx with hAj
  have h2 : blockX.det
      = (Pp • ((X : F[X]) • Ax) - (-((X : F[X]) • Bx)) * Aj * ((X : F[X]) • Cx)).det :=
    mul_right_cancel₀ hPne (det_fromBlocks_mul_det _ _ _ _)
  have e1 : Aj = Pp • (1 : Matrix ι ι F[X]) + (X : F[X]) • (Aj * Dx) := by
    have := adjugate_mul Mx
    rw [hMx, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul] at this
    exact sub_eq_iff_eq_add.mp this
  have ek : ∀ k : ℕ, Aj * Dx ^ k = Pp • Dx ^ k + (X : F[X]) • (Aj * Dx ^ (k + 1)) := by
    intro k
    conv_lhs => rw [e1]
    rw [add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc,
      ← pow_succ']
  have hAjx : ∀ M : ℕ, Aj = Pp • (∑ k ∈ Finset.range M, (X : F[X]) ^ k • Dx ^ k)
      + (X : F[X]) ^ M • (Aj * Dx ^ M) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      conv_lhs => rw [ih]
      rw [ek M, Finset.sum_range_succ]
      module
  -- scalars
  set a : F := A default default with ha
  let s : ℕ → F := fun k => (B * D ^ k * Cc : Matrix o o F) default default
  set U : F[X] := (Bx * (Aj * Dx ^ N) * Cx : Matrix o o F[X]) default default with hU
  have hDpow : ∀ k : ℕ, Dx ^ k = (D ^ k).map C := by
    intro k
    have := (map_pow (C : F →+* F[X]).mapMatrix D k)
    simpa [RingHom.mapMatrix_apply] using this.symm
  have hT : ∀ k : ℕ, (Bx * Dx ^ k * Cx : Matrix o o F[X]) default default = C (s k) := by
    intro k
    rw [hBx, hCx, hDpow, ← Matrix.map_mul, ← Matrix.map_mul]; rfl
  set S2 : F[X] := ∑ k ∈ Finset.range N, X ^ k * C (s k) with hS2
  have hBAC : (Bx * Aj * Cx) default default = Pp * S2 + X ^ N * U := by
    have hexp : Bx * Aj * Cx = Pp • (∑ k ∈ Finset.range N, (X : F[X]) ^ k • (Bx * Dx ^ k * Cx))
        + (X : F[X]) ^ N • (Bx * (Aj * Dx ^ N) * Cx) := by
      conv_lhs => rw [hAjx N]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_sum, Matrix.sum_mul]
    rw [hexp]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, hT, ← hU,
      hS2]
  have heq : X ^ (N + 1) * C π = Pp * (X * C a) + X ^ 2 * (Pp * S2 + X ^ N * U) := by
    rw [← h1, h2, det_unique]
    have hneg : (-((X : F[X]) • Bx)) * Aj * ((X : F[X]) • Cx)
        = -((X : F[X]) ^ 2 • (Bx * Aj * Cx)) := by
      simp only [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two, smul_neg]
    rw [hneg]
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, hBAC,
      sub_neg_eq_add]
    have : Ax default default = C a := rfl
    rw [this]
  -- divisibility argument
  obtain ⟨q, hq⟩ : (X : F[X]) ∣ Pp - C (Pp.coeff 0) := Polynomial.X_dvd_sub_C
  rw [Polynomial.coeff_zero_eq_eval_zero, hP0] at hq
  have hq' : Pp = 1 + X * q := by
    have : Pp - C 1 = X * q := hq
    rw [C_1] at this
    linear_combination this
  set S1 : F[X] := ∑ k ∈ Finset.range N, C (s k) * X ^ (k + 1) with hS1
  have hS : S1 = X * S2 := by
    rw [hS1, hS2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  set r : F[X] := C a + S1 - C π * X ^ N with hr
  have hmul : Pp * r = X ^ (N + 1) * (-(C π * q) - U) := by
    apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := F))
    rw [hr, hS]
    linear_combination (-1 : F[X]) * heq - (X ^ (N + 1) * C π) * hq'
  have hcop : IsCoprime ((X : F[X]) ^ (N + 1)) Pp := by
    apply IsCoprime.pow_left
    refine ⟨-q, 1, ?_⟩
    linear_combination hq'
  have hdvd : (X : F[X]) ^ (N + 1) ∣ r :=
    hcop.dvd_of_dvd_mul_left ⟨_, hmul⟩
  rw [Polynomial.X_pow_dvd_iff] at hdvd
  have hcoeff : ∀ j, j < N → r.coeff (j + 1) = s j - (if j + 1 = N then π else 0) := by
    intro j hj
    simp only [hr, hS1, coeff_sub, coeff_add, coeff_C, finsetSum_coeff, coeff_C_mul,
      coeff_X_pow, Nat.add_one_ne_zero, ↓reduceIte, zero_add, add_left_inj, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_range, hj]
  constructor
  · intro k hk
    have := hdvd (k + 1) (by omega)
    rw [hcoeff k (by omega), if_neg (by omega), sub_zero] at this
    exact this
  · intro hN
    have := hdvd (N - 1 + 1) (by omega)
    rw [hcoeff (N - 1) (by omega), if_pos (by omega)] at this
    exact sub_eq_zero.mp this

theorem mul_mul_apply_eq {o ι : Type*} [Fintype ι] (B : Matrix o ι F) (M : Matrix ι ι F)
    (Cc : Matrix ι o F) (u u' : o) :
    (B * M * Cc) u u' = (B u) ⬝ᵥ (M *ᵥ fun j => Cc j u') := by
  rw [Matrix.mul_assoc]; rfl

/-- **Lemma 2 (Schur normal form).** -/
theorem schur_normal_form [Infinite F] {n : ℕ} (hn : 2 ≤ n) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : Mn n F →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hdet : ∀ X : Mn n F, (A₀ + A₁ X).det = X.permanent) (hreg : A₀.rank + 1 = m) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι),
      Fintype.card ι + 1 = m ∧ Nonempty (SchurData n F ι) := by
  classical
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  obtain ⟨P, Q, i₀, hP, hQ, hPQ⟩ := exists_normal_form A₀ hreg
  set κ := P.det * Q.det with hκ
  have hκne : κ ≠ 0 := mul_ne_zero hP hQ
  let ι := {i : Fin m // ¬i = i₀}
  let o := {i : Fin m // i = i₀}
  let e : o ⊕ ι ≃ Fin m := Equiv.sumCompl (fun i : Fin m => i = i₀)
  let Nf : Mn (N + 1) F → Matrix (Fin m) (Fin m) F := fun X => P * A₁ X * Q
  have hNadd : ∀ X Y, Nf (X + Y) = Nf X + Nf Y := by
    intro X Y; simp [Nf, mul_add, add_mul]
  have hNsmul : ∀ (s : F) X, Nf (s • X) = s • Nf X := by
    intro s X; simp [Nf]
  let Am : Mn (N + 1) F → Matrix o o F := fun X => Matrix.of fun i j => Nf X i.1 j.1
  let Bm : Mn (N + 1) F → Matrix o ι F := fun X => Matrix.of fun i j => -Nf X i.1 j.1
  let Cm : Mn (N + 1) F → Matrix ι o F := fun X => Matrix.of fun i j => Nf X i.1 j.1
  let Dm : Mn (N + 1) F → Matrix ι ι F := fun X => Matrix.of fun i j => -Nf X i.1 j.1
  have hcore : ∀ X : Mn (N + 1) F,
      (∀ k, k + 1 < N → (Bm X * Dm X ^ k * Cm X : Matrix o o F) default default = 0) ∧
      (1 ≤ N → (Bm X * Dm X ^ (N - 1) * Cm X : Matrix o o F) default default
        = κ * X.permanent) := by
    intro X
    apply schur_core N (Am X) (Bm X) (Cm X) (Dm X) (κ * X.permanent)
    intro t
    have hsub : (diagonal (fun i => if i = i₀ then (0 : F) else 1) + t • Nf X).submatrix e e
        = fromBlocks (t • Am X) (-(t • Bm X)) (t • Cm X) (1 - t • Dm X) := by
      have he1 : ∀ i : o, e (Sum.inl i) = i.1 := fun i => rfl
      have he2 : ∀ i : ι, e (Sum.inr i) = i.1 := fun i => rfl
      ext (i | i) (j | j)
      · have hi : (i : Fin m) = i₀ := i.2
        have hj : (j : Fin m) = i₀ := j.2
        simp [he1, Am, hi, hj]
      · have hij : (i : Fin m) ≠ j := fun h => j.2 (h ▸ i.2)
        simp [he1, he2, Bm, hij]
      · have hij : (i : Fin m) ≠ j := fun h => i.2 (h ▸ j.2)
        simp [he1, he2, Cm, hij]
      · by_cases h : i = j
        · subst h
          have hi : ¬(i : Fin m) = i₀ := i.2
          simp [he2, Dm, hi]
        · have hij : (i : Fin m) ≠ j := fun h' => h (Subtype.ext h')
          simp [he2, Dm, hij, h]
    have hfull : diagonal (fun i => if i = i₀ then (0 : F) else 1) + t • Nf X
        = P * (A₀ + A₁ (t • X)) * Q := by
      rw [map_smul, ← hPQ]
      simp [Nf, mul_add, add_mul]
    rw [← hsub, det_submatrix_equiv_self, hfull, det_mul, det_mul, hdet, permanent_smul]
    simp only [Fintype.card_fin, hκ]
    ring
  have hd : ((default : o) : Fin m) = i₀ := (default : o).2
  have hcardι : Fintype.card ι + 1 = m := by
    have h1 := Fintype.card_subtype_compl (fun i : Fin m => i = i₀)
    simp only [Fintype.card_subtype_eq, Fintype.card_fin] at h1
    have := i₀.isLt
    show Fintype.card {i : Fin m // ¬i = i₀} + 1 = m
    omega
  let b : Mn (N + 1) F →ₗ[F] (ι → F) :=
    { toFun := fun X j => κ⁻¹ * -Nf X i₀ j.1
      map_add' := fun X Y => by funext j; simp [hNadd]; ring
      map_smul' := fun s X => by funext j; simp [hNsmul]; ring }
  let c : Mn (N + 1) F →ₗ[F] (ι → F) :=
    { toFun := fun X i => Nf X i.1 i₀
      map_add' := fun X Y => by funext j; simp [hNadd]
      map_smul' := fun s X => by funext j; simp [hNsmul] }
  let D : Mn (N + 1) F →ₗ[F] Matrix ι ι F :=
    { toFun := fun X => Dm X
      map_add' := fun X Y => by ext i j; simp [Dm, hNadd]; ring
      map_smul' := fun s X => by ext i j; simp [Dm, hNsmul] }
  have hb : ∀ X, b X = κ⁻¹ • (Bm X default) := by
    intro X; funext j; simp [b, Bm, hd]
  have hc : ∀ X, c X = fun j => Cm X j default := by
    intro X; funext j; simp [c, Cm, hd]
  have hbc : ∀ X k, b X ⬝ᵥ ((D X) ^ k *ᵥ c X)
      = κ⁻¹ * (Bm X * Dm X ^ k * Cm X : Matrix o o F) default default := by
    intro X k
    rw [hb, hc, smul_dotProduct, mul_mul_apply_eq]
    rfl
  refine ⟨ι, inferInstance, inferInstance, hcardι, ⟨{
    b := b, c := c, D := D, hlow := ?_, htop := ?_ }⟩⟩
  · intro k hk X
    rw [hbc, (hcore X).1 k (by omega), mul_zero]
  · intro X
    rw [hbc, show N + 1 - 2 = N - 1 by omega, (hcore X).2 (by omega),
      inv_mul_cancel_left₀ hκne]

end PermN
