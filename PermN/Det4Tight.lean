import PermN.DetGen
import PermN.Smin

/-!
# `sdc(det_4) ≥ 23`

Every symmetric determinantal representation of the `4 × 4` determinant over an infinite
field with `2 ≠ 0` has size at least `23`.

Proof.  In the symmetric Schur normal form let `K = ker b`, `u = 16 - dim K`, `h = |ι|`.
* If `dim K ≤ 7`, the Krylov bound of `Det4.lean` gives `h ≥ 36 - 2 dim K ≥ 22`.
* Otherwise `dim K = 8` (Flanders).  Equality case: the pivot cells of `K` contain no matching
  of size `3` and there are `8` of them, so they fill two rows or two columns, and the
  coordinates on these two lines identify `K` with `F⁴ × F⁴`.  For `z ∈ K` with rows `z₂, z₃`
  on these lines and `y` with rows `y₁, y₄` on the other two, the `λ²`-coefficient of
  `det(z + λ y)` is `± det(y₁, z₂, z₃, y₄)`; it equals `⟪D(z)ᵀ b(y), D(z)ᵀ b(y)⟫_M`.  The vectors
  `D(z)ᵀ b(y)` lie in `U^⊥`, `U = range b`, and on `U^⊥ / rad` (dimension `≤ h - 2u = h - 16`)
  the form is nondegenerate.  By `Smin.no_rep` this dimension is at least `6`, so `h ≥ 22`.
-/

open Matrix Module Polynomial

set_option linter.unusedSectionVars false

namespace PermN.Det4T

open PermN PermN.Det4 PermN.DetGen PermN.Smin

/-! ### Two rows of a determinant -/

section Rows

variable {F : Type*} [Field F]

theorem updateRow_comm' {n : ℕ} (N : Mn n F) {c d : Fin n} (hcd : c ≠ d) (x y : Fin n → F) :
    (N.updateRow c x).updateRow d y = (N.updateRow d y).updateRow c x := by
  ext i j
  by_cases hi : i = c
  · subst hi; simp [updateRow_apply, hcd]
  · by_cases hi' : i = d
    · subst hi'; simp [updateRow_apply, hi]
    · simp [updateRow_apply, hi, hi']

theorem updateRow_self_other {n : ℕ} (N : Mn n F) {c d : Fin n} (hcd : c ≠ d) (x : Fin n → F) :
    (N.updateRow c x).updateRow d (N d) = N.updateRow c x := by
  conv_lhs => rw [show N d = (N.updateRow c x) d from (updateRow_ne (Ne.symm hcd)).symm]
  exact updateRow_eq_self _ _

theorem det_two_rows {n : ℕ} (N : Mn n F) {c d : Fin n} (hcd : c ≠ d) (u w : Fin n → F)
    (lam : F) :
    det ((N.updateRow c (N c + lam • u)).updateRow d (N d + lam • w))
      = det N + lam * (det (N.updateRow c u) + det (N.updateRow d w))
        + lam ^ 2 * det ((N.updateRow d w).updateRow c u) := by
  rw [det_updateRow_add, det_updateRow_smul, updateRow_self_other N hcd,
    updateRow_comm' N hcd, det_updateRow_add, det_updateRow_smul, det_updateRow_add,
    det_updateRow_smul, updateRow_eq_self,
    show (N.updateRow d w).updateRow c (N c) = N.updateRow d w by
      conv_lhs => rw [show N c = (N.updateRow d w) c from (updateRow_ne hcd).symm]
      exact updateRow_eq_self _ _]
  ring

theorem det_rows_perm (a b c d : Fin 4 → F) : det (Matrix.of ![b, c, a, d]) = d4 a b c d := by
  simp [d4, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- Identity or transpose. -/
def tf (tr : Bool) : Mn 4 F →ₗ[F] Mn 4 F :=
  if tr then (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) F F).toLinearMap else LinearMap.id

theorem det_tf (tr : Bool) (X : Mn 4 F) : det (tf tr X) = det X := by
  cases tr <;> simp [tf]

theorem tf_false (X : Mn 4 F) : tf false X = X := by simp [tf]

theorem tf_true (X : Mn 4 F) : tf true X = Xᵀ := by simp [tf]

theorem tf_tf (tr : Bool) (X : Mn 4 F) : tf tr (tf tr X) = X := by
  cases tr <;> simp [tf]

end Rows

/-- Two given rows. -/
def rowsL {F : Type*} [Field F] (c d : Fin 4) : ((Fin 4 → F) × (Fin 4 → F)) →ₗ[F] Mn 4 F where
  toFun w := Matrix.of fun i j => if i = c then w.1 j else if i = d then w.2 j else 0
  map_add' w w' := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    split_ifs <;> simp
  map_smul' s w := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp

theorem inj_pair {a b : Fin 4} (hab : a ≠ b) : Function.Injective ![a, b] := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij hab
  · exact absurd hij.symm hab
  · rfl

/-! ### The equality case of Flanders for `n = 4` -/

section Flanders

variable {F : Type*} [Field F]

theorem pivot_zero {n : ℕ} (K : Submodule F (Mn n F)) {v : Mn n F} (hv : v ∈ K)
    (h0 : ∀ p ∈ pivots K, v p.1 p.2 = 0) : v = 0 := by
  classical
  by_contra hne
  obtain ⟨q0, hq0⟩ : ∃ q : Cell n, v q.1 q.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (by ext i j; exact h (i, j))
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun q : Cell n => v q.1 q.2 ≠ 0) wt ⟨q0, by simp [hq0]⟩
  have hpv : v p.1 p.2 ≠ 0 := by simpa using hp
  have hpiv : p ∈ pivots K := by
    rw [mem_pivots]
    refine ⟨(v p.1 p.2)⁻¹ • v, K.smul_mem _ hv, by simp [hpv], ?_⟩
    intro q hq
    have : v q.1 q.2 = 0 := by
      by_contra h
      exact absurd (hmin q (by simp [h])) (not_le.mpr hq)
    simp [this]
  exact hpv (h0 p hpiv)

theorem no_emb_pred [Infinite F] {n : ℕ} (hn : 2 ≤ n) (K : Submodule F (Mn n F))
    (hK : ∀ z ∈ K, ∀ p : Cell n, Δ p (det : Mn n F → F) z = 0)
    (hemb : Emb (Pdiag (n - 1)) (pivots K)) : False := by
  classical
  obtain ⟨ρ, γ, hemb⟩ := hemb
  obtain ⟨coef, hcoef⟩ := z0_span (F := F) ρ γ (Pdiag (n - 1)) (pivots K) hemb
  set l : Fin n := ⟨n - 1, by omega⟩ with hl
  have hg := (PermN.DetN.good_det (R := F) (n := n)).diff (ρ l, γ l)
  have h := torus K hg.poly hg.hom (fun z hz => hK z hz _) coef
  rw [← hcoef] at h
  obtain ⟨σ, hσ, hσdet⟩ := det_submatrix_equiv_sign (F := F) ρ γ
  have hsub := Δ_submatrix ρ γ (g := (det : Mn n F → F)) (g' := fun z => σ * det z)
    (fun z => hσdet z) (l, l) (z0 ρ γ (Pdiag (n - 1)))
  rw [z0_submatrix] at hsub
  have hrhs : Δ (ρ l, γ l) (fun z : Mn n F => σ * det z) (z0 ρ γ (Pdiag (n - 1))) = 0 := by
    simp only [Δ] at h ⊢
    rw [← mul_sub, h, mul_zero]
  rw [hrhs] at hsub
  simp only [Δ] at hsub
  rw [PermN.DetN.Ind_diag_add_E (by omega), det_one, PermN.DetN.det_Ind_diag (by omega)] at hsub
  simp at hsub

/-- The coordinates on the pivot cells, a linear isomorphism when there are `dim K` pivots. -/
noncomputable def pivL {n : ℕ} (K : Submodule F (Mn n F)) : K →ₗ[F] (pivots K → F) where
  toFun v p := (v : Mn n F) p.1.1 p.1.2
  map_add' v w := by funext p; simp
  map_smul' s v := by funext p; simp

theorem pivL_bij {n : ℕ} (K : Submodule F (Mn n F)) (h : finrank F K = (pivots K).card) :
    Function.Bijective (pivL K) := by
  have hinj : Function.Injective (pivL K) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    exact Subtype.ext (pivot_zero K v.2 fun p hp => congrFun hv ⟨p, hp⟩)
  refine ⟨hinj, ?_⟩
  rwa [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
  rw [h, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- **Equality case of Flanders for `n = 4`.**  An `8`-dimensional space of `4 × 4` matrices of
rank `≤ 2` is parametrized by two full rows or two full columns. -/
theorem flanders_eq [Infinite F] (K : Submodule F (Mn 4 F))
    (hK : ∀ z ∈ K, ∀ p : Cell 4, Δ p (det : Mn 4 F → F) z = 0) (h8 : finrank F K = 8) :
    ∃ (tr : Bool) (a b : Fin 4), a ≠ b ∧
      ∃ ζ : ((Fin 4 → F) × (Fin 4 → F)) →ₗ[F] Mn 4 F, (∀ w, ζ w ∈ K) ∧
        ∀ w, tf tr (ζ w) a = w.1 ∧ tf tr (ζ w) b = w.2 := by
  classical
  have hle : (pivots K).card ≤ 8 := by
    by_contra hlt
    push Not at hlt
    exact no_emb_pred (n := 4) (by norm_num) K hK
      (emb_diag (pivots K) (4 - 1) (by norm_num) (by simpa using hlt))
  have hcard : (pivots K).card = 8 := le_antisymm hle (h8 ▸ finrank_le_card_pivots K)
  have hbij := pivL_bij K (by rw [h8, hcard])
  set e := LinearEquiv.ofBijective (pivL K) hbij with he
  have he_apply : ∀ (g : pivots K → F) (p : Cell 4) (hp : p ∈ pivots K),
      ((e.symm g : K) : Mn 4 F) p.1 p.2 = g ⟨p, hp⟩ := by
    intro g p hp
    exact congrFun (e.apply_symm_apply g) ⟨p, hp⟩
  rcases emb_diag_or_cover (pivots K) (4 - 1) (by norm_num) with hemb | ⟨A, N, hcov, hAN⟩
  · exact (no_emb_pred (n := 4) (by norm_num) K hK hemb).elim
  have hb := card_le_of_cover (pivots K) A N hcov
  have hA4 : A.card ≤ 4 := by simpa using Finset.card_le_univ A
  rw [hcard] at hb
  have hcases : (A.card = 2 ∧ N.card = 0) ∨ (A.card = 4 ∧ N.card = 2) := by
    have hN : N.card + 2 ≤ A.card := by omega
    have hNle : N.card ≤ 2 := by omega
    interval_cases hAc : A.card <;> interval_cases hNc : N.card <;> simp_all
  rcases hcases with ⟨hA2, hN0⟩ | ⟨hA4', hN2⟩
  · -- two full rows
    have hN : N = ∅ := Finset.card_eq_zero.mp hN0
    obtain ⟨a, b, hab, hAc⟩ := Finset.card_eq_two.mp (by
      rw [Finset.card_compl, Fintype.card_fin, hA2] : Aᶜ.card = 2)
    have hpiv : ∀ j, (a, j) ∈ pivots K ∧ (b, j) ∈ pivots K := by
      have hsub : pivots K ⊆ Aᶜ ×ˢ Finset.univ := by
        intro p hp
        refine Finset.mem_product.mpr ⟨Finset.mem_compl.mpr fun hpA => ?_, Finset.mem_univ _⟩
        have := hcov p hp hpA
        simp [hN] at this
      have heq : pivots K = Aᶜ ×ˢ Finset.univ := Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_product, hAc, Finset.card_univ, Fintype.card_fin, hcard,
          Finset.card_pair hab])
      intro j
      rw [heq, hAc]
      simp
    let G : ((Fin 4 → F) × (Fin 4 → F)) →ₗ[F] (pivots K → F) :=
      { toFun := fun w p => if p.1.1 = a then w.1 p.1.2 else w.2 p.1.2
        map_add' := fun w w' => by
          funext p; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> rfl
        map_smul' := fun s w => by
          funext p
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]
          split_ifs <;> rfl }
    refine ⟨false, a, b, hab, K.subtype ∘ₗ e.symm.toLinearMap ∘ₗ G, fun w => (e.symm (G w)).2,
      fun w => ⟨?_, ?_⟩⟩
    · funext j
      rw [tf_false]
      show ((e.symm (G w) : K) : Mn 4 F) a j = w.1 j
      rw [he_apply (G w) (a, j) (hpiv j).1]
      simp [G]
    · funext j
      rw [tf_false]
      show ((e.symm (G w) : K) : Mn 4 F) b j = w.2 j
      rw [he_apply (G w) (b, j) (hpiv j).2]
      simp [G, Ne.symm hab]
  · -- two full columns
    obtain ⟨a, b, hab, hNc⟩ := Finset.card_eq_two.mp hN2
    have hAu : A = Finset.univ := Finset.eq_univ_of_card A (by simpa using hA4')
    have hpiv : ∀ i, (i, a) ∈ pivots K ∧ (i, b) ∈ pivots K := by
      have hsub : pivots K ⊆ Finset.univ ×ˢ N := by
        intro p hp
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _, hcov p hp (by simp [hAu])⟩
      have heq : pivots K = Finset.univ ×ˢ N := Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_product, hNc, Finset.card_univ, Fintype.card_fin, hcard,
          Finset.card_pair hab])
      intro i
      rw [heq, hNc]
      simp
    let G : ((Fin 4 → F) × (Fin 4 → F)) →ₗ[F] (pivots K → F) :=
      { toFun := fun w p => if p.1.2 = a then w.1 p.1.1 else w.2 p.1.1
        map_add' := fun w w' => by
          funext p; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> rfl
        map_smul' := fun s w => by
          funext p
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]
          split_ifs <;> rfl }
    refine ⟨true, a, b, hab, K.subtype ∘ₗ e.symm.toLinearMap ∘ₗ G, fun w => (e.symm (G w)).2,
      fun w => ⟨?_, ?_⟩⟩
    · funext i
      rw [tf_true]
      show ((e.symm (G w) : K) : Mn 4 F) i a = w.1 i
      rw [he_apply (G w) (i, a) (hpiv i).1]
      simp [G]
    · funext i
      rw [tf_true]
      show ((e.symm (G w) : K) : Mn 4 F) i b = w.2 i
      rw [he_apply (G w) (i, b) (hpiv i).2]
      simp [G, Ne.symm hab]

end Flanders

/-! ### The radical quotient of a symmetric form -/

section Quot

variable {F : Type*} [Field F] {E : Type*} [AddCommGroup E] [Module F E]
  (q0 : E →ₗ[F] E →ₗ[F] F) (hs : ∀ x y, q0 x y = q0 y x)

/-- The form induced on `E / rad`. -/
noncomputable def qbar : (E ⧸ LinearMap.ker q0) →ₗ[F] (E ⧸ LinearMap.ker q0) →ₗ[F] F :=
  (LinearMap.ker q0).liftQ ((LinearMap.ker q0).liftQ q0 le_rfl).flip (by
    intro r hr
    rw [LinearMap.mem_ker]
    refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.flip_apply,
      Submodule.liftQ_apply, LinearMap.zero_apply]
    rw [hs, LinearMap.mem_ker.mp hr, LinearMap.zero_apply])

theorem qbar_mk (x y : E) :
    qbar q0 hs (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = q0 x y := by
  simp [qbar, hs y x]

theorem qbar_symm (x y : E ⧸ LinearMap.ker q0) : qbar q0 hs x y = qbar q0 hs y x := by
  induction x using Submodule.Quotient.induction_on
  induction y using Submodule.Quotient.induction_on
  rw [qbar_mk, qbar_mk, hs]

theorem qbar_nondeg (x : E ⧸ LinearMap.ker q0) (h : ∀ y, qbar q0 hs x y = 0) : x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
    ext y
    rw [← qbar_mk q0 hs, h, LinearMap.zero_apply]

end Quot

/-! ### The bound -/

section Main

variable {F : Type*} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The Krylov bound of `Det4.lean`, kept with `dim K`. -/
theorem card_ge22_of_le7 [Infinite F] (h2 : (2 : F) ≠ 0)
    (S : SchurDataV (det : Mn 4 F → F) 4 ι) (M : Matrix ι ι F) (hM : Mᵀ = M)
    (hinj : Function.Injective M.mulVec) (hcM : ∀ y, S.c y = M *ᵥ S.b y)
    (hDM : ∀ z, S.D z * M = M * (S.D z)ᵀ)
    (h7 : finrank F (LinearMap.ker S.b ⊓ LinearMap.ker S.c : Submodule F (Mn 4 F)) ≤ 7) :
    22 ≤ Fintype.card ι := by
  have htop : ∀ y : Mn 4 F, tri (S.b y) (S.D y ^ (1 + 1)) (S.c y) = y.det := fun y => S.htop y
  have hpol : ∀ z, S.b z = 0 → S.c z = 0 → ∀ k, k ≤ 1 → ∀ y y' : Mn 4 F,
      tri (S.b y) (S.D z ^ k) (S.c y') + tri (S.b y') (S.D z ^ k) (S.c y) = 0 :=
    fun z hbz hcz k hk y y' =>
      pol_gen S.b S.c S.D hbz hcz (r := 1) (fun k hk y => S.hlow k (by omega) y) k hk y y'
  have hB := budget4_sym S.b S.c S.D M hcM hDM h2 hM hinj hpol
  set K : Submodule F (Mn 4 F) := LinearMap.ker S.b ⊓ LinearMap.ker S.c with hK
  have hKb : ∀ z ∈ K, S.b z = 0 := fun z hz => LinearMap.mem_ker.mp hz.1
  have hKc : ∀ z ∈ K, S.c z = 0 := fun z hz => LinearMap.mem_ker.mp hz.2
  have hV : finrank F (Mn 4 F) = 16 := by simp [Module.finrank_matrix]
  by_cases hcard : (2 - 1) * 4 < (pivots K).card
  · obtain ⟨ρ, γ, hemb⟩ := emb_diag (pivots K) 2 (by norm_num) hcard
    obtain ⟨z, hz, hdz⟩ := pattern_minor_det K (Pdiag 2) ρ γ hemb
      (fun i => cb (P2 i)) (fun j => cb (Q2 j)) hdet4
    have key := krylov_bound_4_B S.b S.c S.D (hpol z (hKb z hz) (hKc z hz))
      (fun i => (E (ρ (cb (P2 i)).1, γ (cb (P2 i)).2) : Mn 4 F))
      (fun j => (E (ρ (cb (Q2 j)).1, γ (cb (Q2 j)).2) : Mn 4 F))
      (hB.lin z (hKb z hz) (hKc z hz) (Fin 4) _)
      (fun a ha => by
        apply Matrix.eq_zero_of_vecMul_eq_zero hdz
        funext j
        simp only [vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
        rw [← ha j]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hess_det S.b S.c S.D (hKb z hz) (hKc z hz) htop])
    rw [hV, Fintype.card_fin] at key
    have key' : 2 * 16 + 4 ≤ Fintype.card ι + 2 * finrank F K := by
      convert key using 3
    omega
  · push Not at hcard
    have hKdim := (finrank_le_card_pivots K).trans hcard
    have key := krylov_bound_4_B S.b S.c S.D (hpol 0 (map_zero _) (map_zero _)) (κ := Fin 0)
      Fin.elim0 Fin.elim0 (hB.lin 0 (map_zero _) (map_zero _) (Fin 0) Fin.elim0)
      (fun a _ => Subsingleton.elim _ _)
    rw [hV] at key
    simp only [Fintype.card_fin, add_zero] at key
    have key' : 2 * 16 ≤ Fintype.card ι + 2 * finrank F K := by
      convert key using 3
    omega

theorem card_ge22 [Infinite F] (h2 : (2 : F) ≠ 0)
    (S : SchurDataV (det : Mn 4 F → F) 4 ι) (M : Matrix ι ι F) (hM : Mᵀ = M)
    (hinj : Function.Injective M.mulVec) (hcM : ∀ y, S.c y = M *ᵥ S.b y)
    (hDM : ∀ z, S.D z * M = M * (S.D z)ᵀ) : 22 ≤ Fintype.card ι := by
  set K : Submodule F (Mn 4 F) := LinearMap.ker S.b ⊓ LinearMap.ker S.c with hK
  have hKb : ∀ z ∈ K, S.b z = 0 := fun z hz => LinearMap.mem_ker.mp hz.1
  have hKc : ∀ z ∈ K, S.c z = 0 := fun z hz => LinearMap.mem_ker.mp hz.2
  have htop : ∀ y : Mn 4 F, tri (S.b y) (S.D y ^ (1 + 1)) (S.c y) = y.det := fun y => S.htop y
  have hgrad : ∀ z ∈ K, ∀ p : Cell 4, Δ p (det : Mn 4 F → F) z = 0 := fun w hw p =>
    PermN.DetN.grad_zero_det S.b S.c S.D (hKb w hw) (hKc w hw) (r := 1) htop p
  have hK8 : finrank F K ≤ 8 := by
    simpa using PermN.DetN.finrank_le_of_grad_zero (F := F) (n := 4) (by norm_num) K hgrad
  by_cases h7 : finrank F K ≤ 7
  · exact card_ge22_of_le7 h2 S M hM hinj hcM hDM h7
  have h8 : finrank F K = 8 := by omega
  by_contra hlt
  push Not at hlt
  -- the identities of the symmetric normal form
  have hsym : ∀ z k (y y' : Mn 4 F),
      tri (S.b y) (S.D z ^ k) (S.c y') = tri (S.b y') (S.D z ^ k) (S.c y) := by
    intro z k y y'
    have hN : (S.D z ^ k * M)ᵀ = S.D z ^ k * M := by
      rw [Matrix.transpose_mul, hM, Matrix.transpose_pow, ← pow_mul_M _ _ (hDM z)]
    simp only [tri, hcM, mulVec_mulVec]
    rw [dotProduct_mulVec, ← mulVec_transpose, hN, dotProduct_comm]
  have hlow0 : ∀ z ∈ K, ∀ k, k ≤ 1 → ∀ y y' : Mn 4 F, tri (S.b y) (S.D z ^ k) (S.c y') = 0 := by
    intro z hz k hk y y'
    have e := pol_gen S.b S.c S.D (hKb z hz) (hKc z hz) (r := 1)
      (fun k hk y => S.hlow k (by omega) y) k hk y y'
    rw [hsym z k y' y] at e
    have : (2 : F) * tri (S.b y) (S.D z ^ k) (S.c y') = 0 := by linear_combination e
    exact (mul_eq_zero.mp this).resolve_left h2
  have hkey : ∀ z i j (y y' : Mn 4 F),
      ((S.D z)ᵀ ^ i *ᵥ S.b y) ⬝ᵥ (M *ᵥ ((S.D z)ᵀ ^ j *ᵥ S.b y'))
        = tri (S.b y) (S.D z ^ (i + j)) (S.c y') := by
    intro z i j y y'
    rw [tri, hcM, ← vecMul_transpose, ← dotProduct_mulVec]
    simp only [mulVec_mulVec]
    congr 2
    simp only [Matrix.transpose_pow, Matrix.transpose_transpose]
    rw [← pow_mul_M _ _ (hDM z) j, ← Matrix.mul_assoc, ← pow_add]
  have hsymM : ∀ x y : ι → F, x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := fun x y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]
  -- dimensions: `u = dim range b = 8`
  have hKker : K = LinearMap.ker S.b := by
    refine inf_eq_left.mpr fun z hz => ?_
    rw [LinearMap.mem_ker] at hz ⊢
    rw [hcM, hz, mulVec_zero]
  have hrn := LinearMap.finrank_range_add_finrank_ker S.b
  rw [← hKker, h8, show finrank F (Mn 4 F) = 16 by simp [Module.finrank_matrix]] at hrn
  -- the space `U^⊥` and the form on it
  set Wp := perpB S.b M with hWp
  let q0 : Wp →ₗ[F] Wp →ₗ[F] F := LinearMap.mk₂ F (fun x y => (x : ι → F) ⬝ᵥ (M *ᵥ (y : ι → F)))
    (fun x x' y => by simp [add_dotProduct])
    (fun s x y => by simp [smul_dotProduct])
    (fun x y y' => by simp [mulVec_add, dotProduct_add])
    (fun s x y => by simp [mulVec_smul, dotProduct_smul])
  have hq0 : ∀ x y : Wp, q0 x y = (x : ι → F) ⬝ᵥ (M *ᵥ (y : ι → F)) := fun _ _ => rfl
  have hs : ∀ x y, q0 x y = q0 y x := fun x y => by rw [hq0, hq0, hsymM]
  have hUW : finrank F (LinearMap.range S.b) + finrank F Wp ≤ Fintype.card ι :=
    pair_bound h2 M hM hinj _ _ fun _ ⟨y, hy⟩ w hw => by rw [← hy]; exact hw y
  have hUle : LinearMap.range S.b ≤ Wp := by
    rintro _ ⟨y, rfl⟩ y'
    have := hkey 0 0 0 y' y
    simp only [pow_zero, one_mulVec, zero_add] at this
    rw [this]
    exact hlow0 0 (Submodule.zero_mem _) 0 (Nat.zero_le _) y' y
  have hRad : (LinearMap.range S.b).comap Wp.subtype ≤ LinearMap.ker q0 := by
    intro x hx
    obtain ⟨y, hy⟩ := hx
    rw [LinearMap.mem_ker]
    ext w
    rw [hq0, LinearMap.zero_apply]
    have : (x : ι → F) = S.b y := hy.symm
    rw [this]
    exact w.2 y
  have hRdim : finrank F (LinearMap.range S.b) ≤ finrank F (LinearMap.ker q0) := by
    have := Submodule.finrank_mono hRad
    rwa [LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hUle)] at this
  have hquot := Submodule.finrank_quotient_add_finrank (LinearMap.ker q0)
  have hdim5 : finrank F (Wp ⧸ LinearMap.ker q0) ≤ 5 := by omega
  -- the parametrization of `K`
  obtain ⟨tr, a, b, hab, ζ, hζK, hζ⟩ := flanders_eq K hgrad h8
  obtain ⟨σ, hσ⟩ := perm_of_inj_fin (n := 4) (r := 2) (by norm_num) ![a, b] (inj_pair hab)
  have hσ0 : σ 0 = a := hσ 0
  have hσ1 : σ 1 = b := hσ 1
  set cc := σ 2 with hcc
  set dd := σ 3 with hdd
  have hcd : cc ≠ dd := fun h => by simpa using σ.injective h
  let ηr := rowsL (F := F) cc dd
  let η : ((Fin 4 → F) × (Fin 4 → F)) →ₗ[F] Mn 4 F := tf tr ∘ₗ ηr
  -- the Hessian identity
  set κ : F := (((Equiv.Perm.sign σ.symm : ℤˣ) : ℤ) : F) with hκ
  have hκ0 : κ ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ.symm) with h | h <;> simp [hκ, h]
  have hhess : ∀ wy wz : (Fin 4 → F) × (Fin 4 → F),
      tri (S.b (η wy)) (S.D (ζ wz) ^ 2) (S.c (η wy)) = κ * d4 wy.1 wz.1 wz.2 wy.2 := by
    intro wy wz
    set z := ζ wz with hz
    set zr := tf tr z with hzr
    have hzK : z ∈ K := hζK wz
    obtain ⟨R, hR⟩ := det_line S.b S.c S.D (hKb z hzK) (hKc z hzK) htop (η wy)
    have hexp : ∀ lam : F, det (z + lam • η wy)
        = det zr + lam * (det (zr.updateRow cc wy.1) + det (zr.updateRow dd wy.2))
          + lam ^ 2 * det ((zr.updateRow dd wy.2).updateRow cc wy.1) := by
      intro lam
      rw [← det_tf tr, map_add, map_smul, show tf tr (η wy) = ηr wy from tf_tf tr _,
        ← det_two_rows zr hcd]
      congr 1
      ext i j
      by_cases hi : i = dd
      · subst hi; simp [updateRow_apply, ηr, rowsL, Ne.symm hcd, hzr]
      · by_cases hi' : i = cc
        · subst hi'; simp [updateRow_apply, ηr, rowsL, hi, hzr]
        · simp [updateRow_apply, ηr, rowsL, hi, hi', hzr]
    obtain ⟨-, -, hc2⟩ := coeffs_low (det zr)
      (det (zr.updateRow cc wy.1) + det (zr.updateRow dd wy.2))
      (det ((zr.updateRow dd wy.2).updateRow cc wy.1))
      (tri (S.b (η wy)) (S.D z ^ (1 + 1)) (S.c (η wy)))
      (tri (S.b (η wy)) (S1 (S.D z) (S.D (η wy)) (1 + 1)) (S.c (η wy))) R
      (fun x => by rw [← hR x, hexp x]; ring)
    rw [show (2 : ℕ) = 1 + 1 from rfl, ← hc2]
    have hmat : (zr.updateRow dd wy.2).updateRow cc wy.1
        = (Matrix.of ![wz.1, wz.2, wy.1, wy.2]).submatrix σ.symm id := by
      have h0c : σ 0 ≠ cc := fun h => absurd (σ.injective h) (by decide)
      have h0d : σ 0 ≠ dd := fun h => absurd (σ.injective h) (by decide)
      have h1c : σ 1 ≠ cc := fun h => absurd (σ.injective h) (by decide)
      have h1d : σ 1 ≠ dd := fun h => absurd (σ.injective h) (by decide)
      have hza := (hζ wz).1
      have hzb := (hζ wz).2
      ext i j
      obtain ⟨k, rfl⟩ := σ.surjective i
      rw [submatrix_apply, Equiv.symm_apply_apply]
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
      · rw [updateRow_ne h0c, updateRow_ne h0d, hσ0]
        simpa using congrFun hza j
      · rw [updateRow_ne h1c, updateRow_ne h1d, hσ1]
        simpa using congrFun hzb j
      · rw [updateRow_self]; simp
      · rw [updateRow_ne (Ne.symm hcd), updateRow_self]; simp
    rw [hmat, Matrix.det_permute, det_rows_perm]
  -- the bilinear map into `U^⊥ / rad`
  have hmem : ∀ wy wz, (S.D (ζ wz))ᵀ *ᵥ S.b (η wy) ∈ Wp := by
    intro wy wz y'
    have := hkey (ζ wz) 0 1 y' (η wy)
    simp only [pow_zero, one_mulVec, pow_one, zero_add] at this
    rw [this]
    simpa using hlow0 _ (hζK wz) 1 le_rfl y' (η wy)
  let Ψ : ((Fin 4 → F) × (Fin 4 → F)) →ₗ[F] ((Fin 4 → F) × (Fin 4 → F)) →ₗ[F]
      (Wp ⧸ LinearMap.ker q0) :=
    LinearMap.mk₂ F (fun wy wz => (LinearMap.ker q0).mkQ ⟨_, hmem wy wz⟩)
      (fun wy wy' wz => by
        rw [← map_add]; congr 1; ext1; simp [mulVec_add])
      (fun s wy wz => by
        rw [← map_smul]; congr 1; ext1; simp [mulVec_smul])
      (fun wy wz wz' => by
        rw [← map_add]; congr 1; ext1; simp [Matrix.transpose_add, add_mulVec])
      (fun s wy wz => by
        rw [← map_smul]; congr 1; ext1; simp [Matrix.transpose_smul, smul_mulVec])
  have H : ∀ y₁ y₄ z₂ z₃, qbar q0 hs (Ψ (y₁, y₄) (z₂, z₃)) (Ψ (y₁, y₄) (z₂, z₃))
      = κ * d4 y₁ z₂ z₃ y₄ := by
    intro y₁ y₄ z₂ z₃
    simp only [Ψ, LinearMap.mk₂_apply, Submodule.mkQ_apply, qbar_mk, hq0]
    have := hkey (ζ (z₂, z₃)) 1 1 (η (y₁, y₄)) (η (y₁, y₄))
    simp only [pow_one] at this
    rw [this, hhess (y₁, y₄) (z₂, z₃)]
  exact no_rep (qbar q0 hs) h2 (qbar_symm q0 hs) (qbar_nondeg q0 hs) hdim5 Ψ hκ0 H

/-- **Regular symmetric representations of `det_4` have size at least `23`.** -/
theorem rsdc_det4_ge23 [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : Mn 4 F →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ X, (A₁ X)ᵀ = A₁ X)
    (hdet : ∀ X, (A₀ + A₁ X).det = X.det) (hreg : A₀.rank + 1 = m) : 23 ≤ m := by
  obtain ⟨ι, _, _, hcard, S, M, hM, hinj, hcM, hDM⟩ :=
    symm_schur_normal_form (V := Mn 4 F) (d := 4) h2 (by norm_num) (det : Mn 4 F → F)
      (fun t X => by rw [det_smul, Fintype.card_fin]) A₀ A₁ hsym₀ hsym₁ hdet hreg
  have := card_ge22 h2 S M hM hinj hcM hDM
  omega

/-- **`sdc(det_4) ≥ 23`**: every symmetric determinantal representation of `det_4` over an
infinite field with `2 ≠ 0` has size at least `23`. -/
theorem sdc_det4_ge23 [Infinite F] (h2 : (2 : F) ≠ 0) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : Mn 4 F →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ X, (A₁ X)ᵀ = A₁ X)
    (hdet : ∀ X, (A₀ + A₁ X).det = X.det) : 23 ≤ m :=
  rsdc_det4_ge23 h2 A₀ A₁ hsym₀ hsym₁ hdet
    (PermN.DetN.regular_of_symm_rep h2 (by norm_num) A₀ A₁ hsym₀ hsym₁ hdet)

end Main

end PermN.Det4T
