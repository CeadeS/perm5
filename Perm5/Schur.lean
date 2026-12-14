/-
Schur normal form (Lemma 2): a regular determinantal representation of `perm₅`
of size `m` yields linear maps `b, c, D` with `h = m - 1` and
`b c = b D c = b D² c = 0`, `b D³ c = perm₅`.
-/
import Perm5.Basic

open Matrix Polynomial

namespace Perm5

variable {F : Type*} [Field F]

/-- The Schur data attached to a regular determinantal representation. -/
structure SchurData (F : Type*) [Field F] (ι : Type) [Fintype ι] [DecidableEq ι] where
  b : M5 F →ₗ[F] (ι → F)
  c : M5 F →ₗ[F] (ι → F)
  D : M5 F →ₗ[F] Matrix ι ι F
  h0 : ∀ X, b X ⬝ᵥ c X = 0
  h1 : ∀ X, b X ⬝ᵥ (D X *ᵥ c X) = 0
  h2 : ∀ X, b X ⬝ᵥ ((D X) ^ 2 *ᵥ c X) = 0
  h3 : ∀ X, b X ⬝ᵥ ((D X) ^ 3 *ᵥ c X) = X.permanent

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

/-- Coefficient comparison in the Schur complement expansion. -/
theorem schur_core {o ι : Type*} [Fintype o] [DecidableEq o] [Unique o] [Fintype ι]
    [DecidableEq ι] [Infinite F]
    (A : Matrix o o F) (B : Matrix o ι F) (Cc : Matrix ι o F) (D : Matrix ι ι F) (π : F)
    (h : ∀ t : F, (fromBlocks (t • A) (-(t • B)) (t • Cc) (1 - t • D)).det = t ^ 5 * π) :
    (B * Cc : Matrix o o F) default default = 0 ∧
    (B * D * Cc : Matrix o o F) default default = 0 ∧
    (B * D ^ 2 * Cc : Matrix o o F) default default = 0 ∧
    (B * D ^ 3 * Cc : Matrix o o F) default default = π := by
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
    by_cases hij : i = j <;> simp [hMx, hDx, Matrix.one_apply, hij] <;> ring
  have h1 : blockX.det = X ^ 5 * C π := by
    apply Polynomial.funext
    intro t
    have hmap : blockX.map (eval t) = fromBlocks (t • A) (-(t • B)) (t • Cc) (1 - t • D) := by
      rw [hblockX, fromBlocks_map, hMxmap]
      congr 1 <;> (ext i j; simp [hAx, hBx, hCx] <;> ring)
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
  have f1 : Aj * Dx = Pp • Dx + (X : F[X]) • (Aj * Dx ^ 2) := by simpa using ek 1
  have f2 : Aj * Dx ^ 2 = Pp • Dx ^ 2 + (X : F[X]) • (Aj * Dx ^ 3) := by simpa using ek 2
  have f3 : Aj * Dx ^ 3 = Pp • Dx ^ 3 + (X : F[X]) • (Aj * Dx ^ 4) := by simpa using ek 3
  have hAjx : Aj = Pp • (1 : Matrix ι ι F[X]) + (X : F[X]) • (Pp • Dx + (X : F[X]) •
      (Pp • Dx ^ 2 + (X : F[X]) • (Pp • Dx ^ 3 + (X : F[X]) • (Aj * Dx ^ 4)))) := by
    calc Aj = Pp • (1 : Matrix ι ι F[X]) + (X : F[X]) • (Aj * Dx) := e1
      _ = _ := by rw [f1, f2, f3]
  -- scalars
  set a : F := A default default with ha
  set s0 : F := (B * Cc : Matrix o o F) default default with hs0
  set s1 : F := (B * D * Cc : Matrix o o F) default default with hs1
  set s2 : F := (B * D ^ 2 * Cc : Matrix o o F) default default with hs2
  set s3 : F := (B * D ^ 3 * Cc : Matrix o o F) default default with hs3
  set U : F[X] := (Bx * (Aj * Dx ^ 4) * Cx : Matrix o o F[X]) default default with hU
  have hT0 : (Bx * Cx) default default = C s0 := by
    rw [hBx, hCx, ← Matrix.map_mul]; rfl
  have hDpow : ∀ k : ℕ, Dx ^ k = (D ^ k).map C := by
    intro k
    have := (map_pow (C : F →+* F[X]).mapMatrix D k)
    simpa [RingHom.mapMatrix_apply] using this.symm
  have hT : ∀ k : ℕ, (Bx * Dx ^ k * Cx : Matrix o o F[X]) default default
      = C ((B * D ^ k * Cc : Matrix o o F) default default) := by
    intro k
    rw [hBx, hCx, hDpow, ← Matrix.map_mul, ← Matrix.map_mul]; rfl
  have hT1 : (Bx * Dx * Cx) default default = C s1 := by
    have := hT 1; simpa using this
  have hBAC : (Bx * Aj * Cx) default default
      = Pp * (C s0 + X * C s1 + X ^ 2 * C s2 + X ^ 3 * C s3) + X ^ 4 * U := by
    have hexp : Bx * Aj * Cx = Pp • (Bx * Cx) + (X : F[X]) • (Pp • (Bx * Dx * Cx) +
        (X : F[X]) • (Pp • (Bx * Dx ^ 2 * Cx) + (X : F[X]) • (Pp • (Bx * Dx ^ 3 * Cx)
          + (X : F[X]) • (Bx * (Aj * Dx ^ 4) * Cx)))) := by
      conv_lhs => rw [hAjx]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one]
    rw [hexp]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hT0, hT1, hT 2, hT 3, ← hU,
      ← hs2, ← hs3]
    ring
  have heq : X ^ 5 * C π
      = Pp * (X * C a) + X ^ 2 * (Pp * (C s0 + X * C s1 + X ^ 2 * C s2 + X ^ 3 * C s3)
        + X ^ 4 * U) := by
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
  set r : F[X] := C a + C s0 * X + C s1 * X ^ 2 + C s2 * X ^ 3 + C (s3 - π) * X ^ 4 with hr
  have hmul : Pp * r = X ^ 5 * (-(C π * q) - U) := by
    apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := F))
    have hq' : Pp = 1 + X * q := by
      have : Pp - C 1 = X * q := hq
      rw [C_1] at this
      linear_combination this
    rw [hr, C_sub]
    linear_combination (-1 : F[X]) * heq - (X ^ 5 * C π) * hq'
  have hcop : IsCoprime ((X : F[X]) ^ 5) Pp := by
    apply IsCoprime.pow_left
    refine ⟨-q, 1, ?_⟩
    have : Pp - C 1 = X * q := hq
    rw [C_1] at this
    linear_combination this
  have hdvd : (X : F[X]) ^ 5 ∣ r :=
    hcop.dvd_of_dvd_mul_left ⟨_, hmul⟩
  rw [Polynomial.X_pow_dvd_iff] at hdvd
  have c1 := hdvd 1 (by norm_num)
  have c2 := hdvd 2 (by norm_num)
  have c3 := hdvd 3 (by norm_num)
  have c4 := hdvd 4 (by norm_num)
  simp [hr, coeff_X, coeff_C, coeff_X_pow, coeff_C_mul, sub_mul] at c1 c2 c3 c4
  exact ⟨c1, c2, c3, sub_eq_zero.mp c4⟩

theorem mul_mul_apply_eq {o ι : Type*} [Fintype ι] (B : Matrix o ι F) (M : Matrix ι ι F)
    (Cc : Matrix ι o F) (u u' : o) :
    (B * M * Cc) u u' = (B u) ⬝ᵥ (M *ᵥ fun j => Cc j u') := by
  rw [Matrix.mul_assoc]; rfl

/-- **Lemma 2 (Schur normal form).** -/
theorem schur_normal_form [Infinite F] {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) F)
    (A₁ : M5 F →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hdet : ∀ X : M5 F, (A₀ + A₁ X).det = X.permanent) (hreg : A₀.rank + 1 = m) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι),
      Fintype.card ι + 1 = m ∧ Nonempty (SchurData F ι) := by
  classical
  obtain ⟨P, Q, i₀, hP, hQ, hPQ⟩ := exists_normal_form A₀ hreg
  set κ := P.det * Q.det with hκ
  have hκne : κ ≠ 0 := mul_ne_zero hP hQ
  let ι := {i : Fin m // ¬i = i₀}
  let o := {i : Fin m // i = i₀}
  let e : o ⊕ ι ≃ Fin m := Equiv.sumCompl (fun i : Fin m => i = i₀)
  let Nf : M5 F → Matrix (Fin m) (Fin m) F := fun X => P * A₁ X * Q
  have hNadd : ∀ X Y, Nf (X + Y) = Nf X + Nf Y := by
    intro X Y; simp [Nf, mul_add, add_mul]
  have hNsmul : ∀ (s : F) X, Nf (s • X) = s • Nf X := by
    intro s X; simp [Nf]
  let Am : M5 F → Matrix o o F := fun X => Matrix.of fun i j => Nf X i.1 j.1
  let Bm : M5 F → Matrix o ι F := fun X => Matrix.of fun i j => -Nf X i.1 j.1
  let Cm : M5 F → Matrix ι o F := fun X => Matrix.of fun i j => Nf X i.1 j.1
  let Dm : M5 F → Matrix ι ι F := fun X => Matrix.of fun i j => -Nf X i.1 j.1
  have hcore : ∀ X : M5 F,
      (Bm X * Cm X : Matrix o o F) default default = 0 ∧
      (Bm X * Dm X * Cm X : Matrix o o F) default default = 0 ∧
      (Bm X * Dm X ^ 2 * Cm X : Matrix o o F) default default = 0 ∧
      (Bm X * Dm X ^ 3 * Cm X : Matrix o o F) default default = κ * X.permanent := by
    intro X
    apply schur_core (Am X) (Bm X) (Cm X) (Dm X) (κ * X.permanent)
    intro t
    have hsub : (diagonal (fun i => if i = i₀ then (0 : F) else 1) + t • Nf X).submatrix e e
        = fromBlocks (t • Am X) (-(t • Bm X)) (t • Cm X) (1 - t • Dm X) := by
      have he1 : ∀ i : o, e (Sum.inl i) = i.1 := fun i => rfl
      have he2 : ∀ i : ι, e (Sum.inr i) = i.1 := fun i => rfl
      ext (i | i) (j | j)
      · have hi : (i : Fin m) = i₀ := i.2
        have hj : (j : Fin m) = i₀ := j.2
        simp [he1, he2, Am, Matrix.diagonal_apply, hi, hj]
      · have hij : (i : Fin m) ≠ j := fun h => j.2 (h ▸ i.2)
        simp [he1, he2, Bm, Matrix.diagonal_apply, hij]
      · have hij : (i : Fin m) ≠ j := fun h => i.2 (h ▸ j.2)
        simp [he1, he2, Cm, Matrix.diagonal_apply, hij]
      · by_cases h : i = j
        · subst h
          have hi : ¬(i : Fin m) = i₀ := i.2
          simp [he1, he2, Dm, Matrix.diagonal_apply, hi]
        · have hij : (i : Fin m) ≠ j := fun h' => h (Subtype.ext h')
          simp [he1, he2, Dm, Matrix.diagonal_apply, Matrix.one_apply, hij, h]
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
  let b : M5 F →ₗ[F] (ι → F) :=
    { toFun := fun X j => κ⁻¹ * -Nf X i₀ j.1
      map_add' := fun X Y => by funext j; simp [hNadd]; ring
      map_smul' := fun s X => by funext j; simp [hNsmul]; ring }
  let c : M5 F →ₗ[F] (ι → F) :=
    { toFun := fun X i => Nf X i.1 i₀
      map_add' := fun X Y => by funext j; simp [hNadd]
      map_smul' := fun s X => by funext j; simp [hNsmul] }
  let D : M5 F →ₗ[F] Matrix ι ι F :=
    { toFun := fun X => Dm X
      map_add' := fun X Y => by ext i j; simp [Dm, hNadd]; ring
      map_smul' := fun s X => by ext i j; simp [Dm, hNsmul] }
  have hb : ∀ X, b X = κ⁻¹ • (Bm X default) := by
    intro X; funext j; simp [b, Bm, hd]
  have hc : ∀ X, c X = fun j => Cm X j default := by
    intro X; funext j; simp [c, Cm, hd]
  refine ⟨ι, inferInstance, inferInstance, hcardι, ⟨{
    b := b, c := c, D := D, h0 := ?_, h1 := ?_, h2 := ?_, h3 := ?_ }⟩⟩
  · intro X
    obtain ⟨c0, -, -, -⟩ := hcore X
    rw [hb, hc, smul_dotProduct]
    have : (Bm X * Cm X : Matrix o o F) default default
        = Bm X default ⬝ᵥ fun j => Cm X j default := rfl
    rw [← this, c0, smul_zero]
  · intro X
    obtain ⟨-, c1, -, -⟩ := hcore X
    rw [hb, hc, smul_dotProduct]
    show κ⁻¹ • (Bm X default ⬝ᵥ (Dm X *ᵥ fun j => Cm X j default)) = 0
    rw [← mul_mul_apply_eq, c1, smul_zero]
  · intro X
    obtain ⟨-, -, c2, -⟩ := hcore X
    rw [hb, hc, smul_dotProduct]
    show κ⁻¹ • (Bm X default ⬝ᵥ (Dm X ^ 2 *ᵥ fun j => Cm X j default)) = 0
    rw [← mul_mul_apply_eq, c2, smul_zero]
  · intro X
    obtain ⟨-, -, -, c3⟩ := hcore X
    rw [hb, hc, smul_dotProduct]
    show κ⁻¹ • (Bm X default ⬝ᵥ (Dm X ^ 3 *ᵥ fun j => Cm X j default)) = X.permanent
    rw [← mul_mul_apply_eq, c3, smul_eq_mul, inv_mul_cancel_left₀ hκne]

end Perm5
