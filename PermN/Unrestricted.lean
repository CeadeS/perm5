/-
Representations whose constant part has a large kernel.

Let `𝒜` be a square matrix of polynomials over a field and let `A₀` be its value at the
origin. If `A₀` has corank `s ≥ 2`, then

* `det 𝒜` lies in the `s`-th power of the ideal of the origin, and
* all partial derivatives of `det 𝒜` lie in a prime ideal of height at most `2 s`
  (at most `2 s - 1` if `𝒜` is symmetric).

The proof uses a Schur complement of size `s` and Krull's height theorem. No dimension
theory of determinantal varieties is used.
-/
import PermN.SymmSchur

open Matrix MvPolynomial

namespace PermN.Unres

/-! ### The Schur complement with the adjugate -/

section Schur

variable {Z W : Type*} [Fintype Z] [Fintype W] [DecidableEq Z] [DecidableEq W]

theorem schur_field {K : Type*} [Field K] (T : Matrix Z Z K) (B : Matrix Z W K)
    (C : Matrix W Z K) (D : Matrix W W K) (hD : D.det ≠ 0) :
    D.det * (D.det • T - B * adjugate D * C).det
      = D.det ^ Fintype.card Z * (fromBlocks T B C D).det := by
  letI := invertibleOfIsUnitDet D (isUnit_iff_ne_zero.mpr hD)
  rw [det_fromBlocks₂₂, invOf_eq_nonsing_inv]
  have h : D.det • T - B * adjugate D * C = D.det • (T - B * D⁻¹ * C) := by
    rw [inv_def, Ring.inverse_eq_inv', smul_sub, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      mul_inv_cancel₀ hD, one_smul]
  rw [h, det_smul]
  ring

theorem schur_domain {R : Type*} [CommRing R] [IsDomain R] (T : Matrix Z Z R)
    (B : Matrix Z W R) (C : Matrix W Z R) (D : Matrix W W R) (hD : D.det ≠ 0) :
    D.det * (D.det • T - B * adjugate D * C).det
      = D.det ^ Fintype.card Z * (fromBlocks T B C D).det := by
  let f := algebraMap R (FractionRing R)
  have hf : Function.Injective f := IsFractionRing.injective R (FractionRing R)
  apply hf
  have hD' : (D.map f).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero_iff _ hf).mpr hD
  have key := schur_field (T.map f) (B.map f) (C.map f) (D.map f) hD'
  have e1 : (D.map f).det = f D.det := by rw [RingHom.map_det]; rfl
  have e2 : (D.map f).det • T.map f - B.map f * adjugate (D.map f) * C.map f
      = (D.det • T - B * adjugate D * C).map f := by
    rw [e1, show adjugate (D.map f) = (adjugate D).map f from (RingHom.map_adjugate f D).symm]
    ext i j
    simp [Matrix.mul_apply, Matrix.sub_apply, map_sum]
  have e3 : fromBlocks (T.map f) (B.map f) (C.map f) (D.map f) = (fromBlocks T B C D).map f :=
    (fromBlocks_map T B C D f).symm
  rw [e2, e3] at key
  rw [map_mul, map_mul, map_pow, ← e1, RingHom.map_det f, RingHom.map_det f]
  exact key

end Schur

/-! ### Ideals and determinants -/

section Ideals

variable {R : Type*} [CommRing R]

theorem prod_mem_of_mem' {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → R) (I : Ideal R)
    {a : ι} (ha : a ∈ s) (h : f a ∈ I) : ∏ i ∈ s, f i ∈ I := by
  rw [← Finset.mul_prod_erase s f ha]
  exact I.mul_mem_right _ h

theorem det_mem_of_row {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) (I : Ideal R)
    (z : ι) (hz : ∀ j, M z j ∈ I) : M.det ∈ I := by
  rw [det_apply]
  refine Ideal.sum_mem _ fun σ _ => ?_
  rw [Units.smul_def]
  refine zsmul_mem ?_ _
  exact prod_mem_of_mem' _ _ I (Finset.mem_univ (σ.symm z)) (by simpa using hz (σ.symm z))

theorem deriv_prod_mem {A : Type*} [CommRing A] [Algebra A R] (D : Derivation A R R)
    (I : Ideal R) {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → R) {a b : ι}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (hfa : f a ∈ I) (hfb : f b ∈ I) :
    D (∏ i ∈ s, f i) ∈ I := by
  rw [← Finset.mul_prod_erase s f ha, Derivation.leibniz]
  have hy : ∏ i ∈ s.erase a, f i ∈ I :=
    prod_mem_of_mem' _ _ I (Finset.mem_erase.mpr ⟨hab.symm, hb⟩) hfb
  rw [smul_eq_mul, smul_eq_mul]
  exact I.add_mem (I.mul_mem_right _ hfa) (I.mul_mem_right _ hy)

theorem deriv_det_mem {A : Type*} [CommRing A] [Algebra A R] (D : Derivation A R R)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) (I : Ideal R) (z₁ z₂ : ι)
    (hne : z₁ ≠ z₂) (h₁ : ∀ j, M z₁ j ∈ I) (h₂ : ∀ j, M z₂ j ∈ I) : D M.det ∈ I := by
  rw [det_apply, map_sum]
  refine Ideal.sum_mem _ fun σ _ => ?_
  rw [Units.smul_def, map_zsmul]
  refine zsmul_mem ?_ _
  exact deriv_prod_mem D I _ _ (Finset.mem_univ (σ.symm z₁)) (Finset.mem_univ (σ.symm z₂))
    (by simpa using hne) (by simpa using h₁ (σ.symm z₁)) (by simpa using h₂ (σ.symm z₂))

theorem det_mem_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) (I : Ideal R)
    (h : ∀ i j, M i j ∈ I) : M.det ∈ I ^ Fintype.card ι := by
  rw [det_apply]
  refine Ideal.sum_mem _ fun σ _ => ?_
  rw [Units.smul_def]
  refine zsmul_mem ?_ _
  have := Ideal.prod_mem_prod (s := Finset.univ) (I := fun _ => I) (x := fun i => M (σ i) i)
    (fun i _ => h _ _)
  simpa [Finset.prod_const] using this

/-- The step with the derivative: if `g * det S = g ^ n * h` and two rows of `S` lie in `I`,
then `g ^ (n + 1) * D h ∈ I`. -/
theorem deriv_step {A : Type*} [CommRing A] [Algebra A R] (D : Derivation A R R)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι R) (I : Ideal R) (z₁ z₂ : ι)
    (hne : z₁ ≠ z₂) (h₁ : ∀ j, S z₁ j ∈ I) (h₂ : ∀ j, S z₂ j ∈ I) (g h : R) (n : ℕ)
    (hn : 1 ≤ n) (hgS : g * S.det = g ^ n * h) : g ^ (n + 1) * D h ∈ I := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hdet : S.det ∈ I := det_mem_of_row S I z₁ h₁
  have hD : D S.det ∈ I := deriv_det_mem D S I z₁ z₂ hne h₁ h₂
  have hL : D (g * S.det) ∈ I := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact I.add_mem (I.mul_mem_left _ hD) (I.mul_mem_right _ hdet)
  have hgS' : g * S.det ∈ I := I.mul_mem_left _ hdet
  have key : g ^ (k + 1 + 1) * D h = g * D (g * S.det) - ((k + 1 : ℕ) : R) * D g * (g * S.det) := by
    rw [hgS, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    ring
  rw [key]
  exact I.sub_mem (I.mul_mem_left _ hL) (I.mul_mem_left _ hgS')

end Ideals

/-! ### Polynomial rings -/

section Poly

variable {σ F : Type*} [Fintype σ] [Field F]

theorem mem_vars_iff (p : MvPolynomial σ F) : p ∈ idealOfVars σ F ↔ constantCoeff p = 0 := by
  have := mem_pow_idealOfVars_iff' (σ := σ) (R := F) 1 p
  rw [pow_one] at this
  rw [this, constantCoeff_eq]
  constructor
  · intro h; exact h 0 (by simp)
  · intro h x hx
    have h0 : x.degree = 0 := by omega
    rw [Finsupp.degree_eq_zero_iff] at h0
    subst h0; exact h

theorem vars_isMaximal : (idealOfVars σ F).IsMaximal := by
  have : idealOfVars σ F = RingHom.ker (constantCoeff (σ := σ) (R := F)) := by
    ext p; rw [mem_vars_iff, RingHom.mem_ker]
  rw [this]
  exact RingHom.ker_isMaximal_of_surjective _ (fun a => ⟨C a, by simp⟩)

/-- Krull's height theorem at the origin. -/
theorem krull_step (G : Finset (MvPolynomial σ F)) (hG0 : ∀ x ∈ G, constantCoeff x = 0)
    (g h : MvPolynomial σ F) (hg : constantCoeff g ≠ 0) (N : ℕ)
    (hmem : ∀ ℓ, g ^ N * pderiv ℓ h ∈ Ideal.span (G : Set (MvPolynomial σ F))) :
    ∃ 𝔭 : Ideal (MvPolynomial σ F), 𝔭.IsPrime ∧ 𝔭.height ≤ G.card ∧ ∀ ℓ, pderiv ℓ h ∈ 𝔭 := by
  have hle : Ideal.span (G : Set (MvPolynomial σ F)) ≤ idealOfVars σ F := by
    rw [Ideal.span_le]; intro x hx; exact (mem_vars_iff x).mpr (hG0 x hx)
  haveI := isPrime_idealOfVars σ F
  obtain ⟨𝔭, hp, hple⟩ := Ideal.exists_minimalPrimes_le hle
  have hprime : 𝔭.IsPrime := hp.1.1
  refine ⟨𝔭, hprime, Ideal.height_le_card_of_mem_minimalPrimes_span_finset hp, fun ℓ => ?_⟩
  have hgp : g ∉ 𝔭 := fun h' => hg ((mem_vars_iff g).mp (hple h'))
  rcases hprime.mem_or_mem (hp.1.2 (hmem ℓ)) with h' | h'
  · exact absurd (hprime.mem_of_pow_mem _ h') hgp
  · exact h'

/-- The order of vanishing at the origin. -/
theorem ord_step {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι (MvPolynomial σ F))
    (hS : ∀ i j, constantCoeff (S i j) = 0) (g h : MvPolynomial σ F) (hg : constantCoeff g ≠ 0)
    (n : ℕ) (hgS : g * S.det = g ^ n * h) : h ∈ idealOfVars σ F ^ Fintype.card ι := by
  have h1 : S.det ∈ idealOfVars σ F ^ Fintype.card ι :=
    det_mem_pow S _ (fun i j => (mem_vars_iff _).mpr (hS i j))
  have h2 : h * g ^ n ∈ idealOfVars σ F ^ Fintype.card ι := by
    rw [mul_comm, ← hgS]; exact Ideal.mul_mem_left _ _ h1
  by_cases hc : Fintype.card ι = 0
  · rw [hc, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  have hrad : (idealOfVars σ F ^ Fintype.card ι).radical = idealOfVars σ F := by
    rw [Ideal.radical_pow (idealOfVars σ F) hc]
    exact (isPrime_idealOfVars σ F).radical
  have hprim : (idealOfVars σ F ^ Fintype.card ι).IsPrimary :=
    Ideal.isPrimary_of_isMaximal_radical (by rw [hrad]; exact vars_isMaximal)
  rcases (Ideal.isPrimary_iff.mp hprim).2 h2 with h3 | h3
  · exact h3
  · rw [hrad] at h3
    exact absurd ((mem_vars_iff g).mp ((isPrime_idealOfVars σ F).mem_of_pow_mem _ h3)) hg

end Poly

/-! ### The block decomposition at the origin -/

section Blocks

variable {σ F : Type*} [Fintype σ] [Field F] [DecidableEq F] {m : ℕ}

/-- If `P A₀ Q = diagonal d` for the value `A₀` of `𝒜` at the origin, the Schur complement
`S` of the block where `d ≠ 0` vanishes at the origin and satisfies
`g * det S = g ^ s * (det P * det Q * det 𝒜)`, where `s` is the number of zeros of `d`. -/
theorem block_data (𝒜 : Matrix (Fin m) (Fin m) (MvPolynomial σ F))
    (P Q : Matrix (Fin m) (Fin m) F) (d : Fin m → F)
    (hPQ : P * 𝒜.map constantCoeff * Q = diagonal d) :
    ∃ (S : Matrix {i // d i = 0} {i // d i = 0} (MvPolynomial σ F)) (g : MvPolynomial σ F),
      constantCoeff g ≠ 0 ∧ (∀ i j, constantCoeff (S i j) = 0) ∧
      g * S.det = g ^ Fintype.card {i // d i = 0} * (C (P.det * Q.det) * 𝒜.det) ∧
      ((𝒜ᵀ = 𝒜 ∧ Q = Pᵀ) → Sᵀ = S) := by
  classical
  set A' : Matrix (Fin m) (Fin m) (MvPolynomial σ F) := P.map C * 𝒜 * Q.map C with hA'
  have hA'0 : ∀ i j, constantCoeff (A' i j) = diagonal d i j := by
    have hP : (P.map (C : F → MvPolynomial σ F)).map constantCoeff = P := by ext; simp
    have hQ : (Q.map (C : F → MvPolynomial σ F)).map constantCoeff = Q := by ext; simp
    have : A'.map constantCoeff = diagonal d := by
      rw [hA', Matrix.map_mul, Matrix.map_mul, hP, hQ, hPQ]
    intro i j
    have := congrFun (congrFun this i) j
    rwa [Matrix.map_apply] at this
  let Z := {i // d i = 0}
  let W := {i // ¬ d i = 0}
  have hne : ∀ (l : W) (j : Z), (l : Fin m) ≠ j := fun l j h => l.2 (h ▸ j.2)
  let T : Matrix Z Z (MvPolynomial σ F) := A'.submatrix (↑) (↑)
  let B : Matrix Z W (MvPolynomial σ F) := A'.submatrix (↑) (↑)
  let Cm : Matrix W Z (MvPolynomial σ F) := A'.submatrix (↑) (↑)
  let Dm : Matrix W W (MvPolynomial σ F) := A'.submatrix (↑) (↑)
  let g := Dm.det
  let S := g • T - B * adjugate Dm * Cm
  have hg : constantCoeff g ≠ 0 := by
    have hDm : Dm.map constantCoeff = diagonal (fun w : W => d w) := by
      ext i j
      rw [Matrix.map_apply]
      show constantCoeff (A' i j) = _
      rw [hA'0]
      by_cases h : i = j
      · subst h; simp
      · rw [diagonal_apply_ne _ (fun h' => h (Subtype.ext h')), diagonal_apply_ne _ h]
    show constantCoeff Dm.det ≠ 0
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hDm, det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun w _ => w.2
  have hS0 : ∀ i j, constantCoeff (S i j) = 0 := by
    intro i j
    have hT : constantCoeff (T i j) = 0 := by
      show constantCoeff (A' i j) = 0
      rw [hA'0]
      by_cases h : (i : Fin m) = j
      · rw [h, diagonal_apply_eq]; exact j.2
      · exact diagonal_apply_ne _ h
    have hC : ∀ l, constantCoeff (Cm l j) = 0 := by
      intro l
      show constantCoeff (A' l j) = 0
      rw [hA'0]; exact diagonal_apply_ne _ (hne l j)
    simp only [S, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, map_sub,
      map_mul, map_sum, hT, hC, mul_zero, Finset.sum_const_zero, sub_zero]
  have hg0 : g ≠ 0 := fun h => hg (by rw [h, map_zero])
  have hblock : (fromBlocks T B Cm Dm).det = A'.det := by
    have : fromBlocks T B Cm Dm = A'.submatrix (Equiv.sumCompl (fun i => d i = 0))
        (Equiv.sumCompl (fun i => d i = 0)) := by
      ext (i | i) (j | j) <;> rfl
    rw [this, det_submatrix_equiv_self]
  have hA'det : A'.det = C (P.det * Q.det) * 𝒜.det := by
    rw [hA', det_mul, det_mul, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det, ← RingHom.map_det, map_mul]
    ring
  refine ⟨S, g, hg, hS0, ?_, ?_⟩
  · rw [schur_domain T B Cm Dm hg0, hblock, hA'det]
  · rintro ⟨h𝒜, hQP⟩
    have hA'T : A'ᵀ = A' := by
      rw [hA', hQP, transpose_mul, transpose_mul, h𝒜]
      simp [Matrix.transpose_map, Matrix.mul_assoc]
    have hTT : Tᵀ = T := by
      refine Matrix.ext fun i j => ?_; show A' j i = A' i j; exact congrFun (congrFun hA'T i) j
    have hCB : Cmᵀ = B := by
      refine Matrix.ext fun i j => ?_; show A' j i = A' i j; exact congrFun (congrFun hA'T i) j
    have hBC : Bᵀ = Cm := by rw [← hCB, transpose_transpose]
    have hDD : Dmᵀ = Dm := by
      refine Matrix.ext fun i j => ?_; show A' j i = A' i j; exact congrFun (congrFun hA'T i) j
    show (g • T - B * adjugate Dm * Cm)ᵀ = g • T - B * adjugate Dm * Cm
    rw [transpose_sub, transpose_smul, transpose_mul, transpose_mul, hTT, hCB, hBC,
      adjugate_transpose, hDD, Matrix.mul_assoc]

end Blocks

/-! ### Main statements -/

section Main

variable {σ F : Type*} [Fintype σ] [Field F] {m : ℕ}

theorem exists_diag_form (A : Matrix (Fin m) (Fin m) F) :
    ∃ (P Q : Matrix (Fin m) (Fin m) F) (d : Fin m → F),
      P.det ≠ 0 ∧ Q.det ≠ 0 ∧ P * A * Q = diagonal d := by
  obtain ⟨L, L', d, h⟩ := Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal A
  exact ⟨_, _, d, by rw [TransvectionStruct.det_toMatrix_prod]; exact one_ne_zero,
    by rw [TransvectionStruct.det_toMatrix_prod]; exact one_ne_zero, h⟩

theorem card_zeros [DecidableEq F] (A P Q : Matrix (Fin m) (Fin m) F) (d : Fin m → F)
    (hP : P.det ≠ 0) (hQ : Q.det ≠ 0) (h : P * A * Q = diagonal d) :
    A.rank + Fintype.card {i // d i = 0} = m := by
  have h1 : (P * A * Q).rank = A.rank := by
    rw [rank_mul_eq_left_of_isUnit_det Q _ (isUnit_iff_ne_zero.mpr hQ),
      rank_mul_eq_right_of_isUnit_det P _ (isUnit_iff_ne_zero.mpr hP)]
  rw [← h1, h, rank_diagonal]
  have := Fintype.card_subtype_compl (fun i : Fin m => d i = 0)
  have h2 := Fintype.card_subtype_le (fun i : Fin m => d i = 0)
  simp only [Fintype.card_fin, ne_eq] at this h2 ⊢
  omega

/-- Common part of the two main statements. -/
theorem main_aux [DecidableEq F] (𝒜 : Matrix (Fin m) (Fin m) (MvPolynomial σ F))
    (P Q : Matrix (Fin m) (Fin m) F) (d : Fin m → F) (hP : P.det ≠ 0) (hQ : Q.det ≠ 0)
    (hPQ : P * 𝒜.map constantCoeff * Q = diagonal d)
    (S : Matrix {i // d i = 0} {i // d i = 0} (MvPolynomial σ F)) (g : MvPolynomial σ F)
    (hg : constantCoeff g ≠ 0) (hS0 : ∀ i j, constantCoeff (S i j) = 0)
    (hgS : g * S.det = g ^ Fintype.card {i // d i = 0} * (C (P.det * Q.det) * 𝒜.det))
    (z₁ z₂ : {i // d i = 0}) (hz : z₁ ≠ z₂) (G : Finset (MvPolynomial σ F))
    (hG0 : ∀ x ∈ G, constantCoeff x = 0)
    (hrow : ∀ j, S z₁ j ∈ Ideal.span (G : Set (MvPolynomial σ F)) ∧
      S z₂ j ∈ Ideal.span (G : Set (MvPolynomial σ F))) :
    𝒜.det ∈ idealOfVars σ F ^ Fintype.card {i // d i = 0} ∧
      ∃ 𝔭 : Ideal (MvPolynomial σ F), 𝔭.IsPrime ∧ 𝔭.height ≤ G.card ∧
        ∀ ℓ, pderiv ℓ 𝒜.det ∈ 𝔭 := by
  have hc : P.det * Q.det ≠ 0 := mul_ne_zero hP hQ
  have hCu : IsUnit (C (P.det * Q.det) : MvPolynomial σ F) :=
    (isUnit_iff_ne_zero.mpr hc).map C
  constructor
  · have := ord_step S hS0 g _ hg _ hgS
    have e : 𝒜.det = C (P.det * Q.det)⁻¹ * (C (P.det * Q.det) * 𝒜.det) := by
      rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
    rw [e]; exact Ideal.mul_mem_left _ _ this
  · have hn : 1 ≤ Fintype.card {i // d i = 0} := Fintype.card_pos_iff.mpr ⟨z₁⟩
    obtain ⟨𝔭, hp, hht, hder⟩ := krull_step G hG0 g (C (P.det * Q.det) * 𝒜.det) hg _
      (fun ℓ => deriv_step (pderiv ℓ) S _ z₁ z₂ hz (fun j => (hrow j).1) (fun j => (hrow j).2)
        g _ _ hn hgS)
    refine ⟨𝔭, hp, hht, fun ℓ => ?_⟩
    have := hder ℓ
    rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul] at this
    rcases hp.mem_or_mem this with h | h
    · exact absurd (Ideal.eq_top_of_isUnit_mem _ h hCu) hp.ne_top
    · exact h

/-- **Corank at least two.** If the value of `𝒜` at the origin has rank at most `m - 2`,
then `det 𝒜` lies in the `s`-th power of the ideal of the origin for some `s ≥ 2`, and all
partial derivatives of `det 𝒜` lie in a prime ideal of height at most `2 s`. -/
theorem corank_two (𝒜 : Matrix (Fin m) (Fin m) (MvPolynomial σ F))
    (hrank : (𝒜.map constantCoeff).rank + 2 ≤ m) :
    ∃ s : ℕ, 2 ≤ s ∧ 𝒜.det ∈ idealOfVars σ F ^ s ∧
      ∃ 𝔭 : Ideal (MvPolynomial σ F), 𝔭.IsPrime ∧ 𝔭.height ≤ (2 * s : ℕ) ∧
        ∀ ℓ, pderiv ℓ 𝒜.det ∈ 𝔭 := by
  classical
  obtain ⟨P, Q, d, hP, hQ, hPQ⟩ := exists_diag_form (𝒜.map constantCoeff)
  have hcard := card_zeros _ P Q d hP hQ hPQ
  have h2 : 2 ≤ Fintype.card {i // d i = 0} := by omega
  obtain ⟨z₁⟩ : Nonempty {i // d i = 0} := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨z₂, hz⟩ := Fintype.exists_ne_of_one_lt_card (by omega) z₁
  obtain ⟨S, g, hg, hS0, hgS, -⟩ := block_data 𝒜 P Q d hPQ
  let G : Finset (MvPolynomial σ F) :=
    Finset.univ.image (fun j => S z₁ j) ∪ Finset.univ.image (fun j => S z₂ j)
  have hG0 : ∀ x ∈ G, constantCoeff x = 0 := by
    intro x hx
    simp only [G, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> exact hS0 _ _
  have hrow : ∀ j, S z₁ j ∈ Ideal.span (G : Set (MvPolynomial σ F)) ∧
      S z₂ j ∈ Ideal.span (G : Set (MvPolynomial σ F)) := fun j =>
    ⟨Ideal.subset_span (by simp [G]), Ideal.subset_span (by simp [G])⟩
  obtain ⟨hord, 𝔭, hp, hht, hder⟩ :=
    main_aux 𝒜 P Q d hP hQ hPQ S g hg hS0 hgS z₂ z₁ hz G hG0 (fun j => (hrow j).symm)
  refine ⟨_, h2, hord, 𝔭, hp, hht.trans ?_, hder⟩
  have : G.card ≤ 2 * Fintype.card {i // d i = 0} := by
    refine (Finset.card_union_le _ _).trans ?_
    have := Finset.card_image_le (s := Finset.univ) (f := fun j => S z₁ j)
    have := Finset.card_image_le (s := Finset.univ) (f := fun j => S z₂ j)
    simp only [Finset.card_univ] at *
    omega
  exact_mod_cast this

/-- **Corank at least two, symmetric case.** For a symmetric matrix the bound on the height
is `2 s - 1`. -/
theorem corank_two_symm (h2F : (2 : F) ≠ 0) (𝒜 : Matrix (Fin m) (Fin m) (MvPolynomial σ F))
    (hsym : 𝒜ᵀ = 𝒜) (hrank : (𝒜.map constantCoeff).rank + 2 ≤ m) :
    ∃ s : ℕ, 2 ≤ s ∧ 𝒜.det ∈ idealOfVars σ F ^ s ∧
      ∃ 𝔭 : Ideal (MvPolynomial σ F), 𝔭.IsPrime ∧ 𝔭.height ≤ (2 * s - 1 : ℕ) ∧
        ∀ ℓ, pderiv ℓ 𝒜.det ∈ 𝔭 := by
  classical
  have hA0 : (𝒜.map constantCoeff)ᵀ = 𝒜.map constantCoeff := by
    rw [← Matrix.transpose_map, hsym]
  obtain ⟨P, d, hP, hPQ⟩ := PermN.exists_congr_diag h2F _ hA0
  have hQ : (Pᵀ).det ≠ 0 := by rwa [det_transpose]
  have hcard := card_zeros _ P Pᵀ d hP hQ hPQ
  have h2 : 2 ≤ Fintype.card {i // d i = 0} := by omega
  obtain ⟨z₁⟩ : Nonempty {i // d i = 0} := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨z₂, hz⟩ := Fintype.exists_ne_of_one_lt_card (by omega) z₁
  obtain ⟨S, g, hg, hS0, hgS, hST⟩ := block_data 𝒜 P Pᵀ d hPQ
  have hSs : Sᵀ = S := hST ⟨hsym, rfl⟩
  let G : Finset (MvPolynomial σ F) :=
    Finset.univ.image (fun j => S z₁ j) ∪ (Finset.univ.erase z₁).image (fun j => S z₂ j)
  have hG0 : ∀ x ∈ G, constantCoeff x = 0 := by
    intro x hx
    simp only [G, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_erase] at hx
    rcases hx with ⟨j, rfl⟩ | ⟨j, -, rfl⟩ <;> exact hS0 _ _
  have hrow : ∀ j, S z₁ j ∈ Ideal.span (G : Set (MvPolynomial σ F)) ∧
      S z₂ j ∈ Ideal.span (G : Set (MvPolynomial σ F)) := by
    intro j
    refine ⟨Ideal.subset_span (by simp [G]), ?_⟩
    by_cases hj : j = z₁
    · subst hj
      have : S z₂ j = S j z₂ := by
        have := congrFun (congrFun hSs j) z₂
        rw [transpose_apply] at this
        exact this
      rw [this]
      exact Ideal.subset_span (by simp [G])
    · exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, rfl⟩)))
  obtain ⟨hord, 𝔭, hp, hht, hder⟩ :=
    main_aux 𝒜 P Pᵀ d hP hQ hPQ S g hg hS0 hgS z₁ z₂ hz.symm G hG0 hrow
  refine ⟨_, h2, hord, 𝔭, hp, hht.trans ?_, hder⟩
  have : G.card ≤ 2 * Fintype.card {i // d i = 0} - 1 := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 := Finset.card_image_le (s := Finset.univ) (f := fun j => S z₁ j)
    have h3 := Finset.card_image_le (s := Finset.univ.erase z₁) (f := fun j => S z₂ j)
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)] at h3
    simp only [Finset.card_univ] at h1 h3
    omega
  exact_mod_cast this

end Main

end PermN.Unres
