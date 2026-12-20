import Mathlib

/-!
# `det(y₁, z₂, z₃, y₄)` is not a quadratic form of dimension `≤ 5`

Let `q` be a nondegenerate symmetric bilinear form on a space `E` of dimension at most `5`
over a field with `2 ≠ 0`.  There is no bilinear map `Ψ : (F⁴ × F⁴) × (F⁴ × F⁴) → E` with
`q(Ψ(y, z), Ψ(y, z)) = κ · det(y₁, z₂, z₃, y₄)` for a constant `κ ≠ 0` (rows of the
determinant).  Dimension `6` is attained, so the minimal dimension is `6`.

Proof.  Write `Ψ = A(y₁, z₂) + B(y₁, z₃) + C(y₄, z₂) + D(y₄, z₃)`.  Substituting zeros gives
1. for every `z`, the values `A(·, z)` and `C(·, z)` span a totally isotropic subspace, hence
   of dimension `≤ 2` (likewise `B, D`);
2. `q(A(y, z), B(y, z')) = 0`;
3. `2 (q(A(y₁, z₂), D(y₄, z₃)) + q(B(y₁, z₃), C(y₄, z₂))) = κ det(y₁, z₂, z₃, y₄)`.
For `z ≠ 0` the kernels of `A(·, z)` and `C(·, z)` have dimension `≥ 2`, and by 3 the vectors
`y₁, z, y₄` are dependent for `y₁, y₄` in these kernels.  This forces `z ∈ ker A(·, z)`, both
kernels of dimension `2`, and `A(·, z), C(·, z)` with the same image.  So `A` is alternating;
then `q(A(y, z), A(y', z'))` is an alternating `4`-form, a multiple `c · det`, and `c ≠ 0`
would give a totally isotropic subspace of dimension `3`.  Hence the image `M` of `A` is
totally isotropic, of dimension `2`, and equal to every `A(·, z)` and `C(·, z)` image
(`z ≠ 0`); likewise `N` for `B, D`.  By 2, `M ⊥ N`, and 3 gives `det ≡ 0`.
-/

open Module Matrix

set_option linter.unusedSectionVars false

namespace PermN.Smin

variable {F : Type*} [Field F]

/-- The determinant of the matrix with rows `a, b, c, d`. -/
def d4 (a b c d : Fin 4 → F) : F := Matrix.det (Matrix.of ![a, b, c, d])

theorem d4_zero3 (a b d : Fin 4 → F) : d4 a b 0 d = 0 :=
  Matrix.det_eq_zero_of_row_eq_zero 2 fun j => by simp

theorem d4_zero4 (a b c : Fin 4 → F) : d4 a b c 0 = 0 :=
  Matrix.det_eq_zero_of_row_eq_zero 3 fun j => by simp

theorem d4_zero1 (b c d : Fin 4 → F) : d4 0 b c d = 0 :=
  Matrix.det_eq_zero_of_row_eq_zero 0 fun j => by simp

theorem d4_zero2 (a c d : Fin 4 → F) : d4 a 0 c d = 0 :=
  Matrix.det_eq_zero_of_row_eq_zero 1 fun j => by simp

theorem d4_swap23 (a b c d : Fin 4 → F) : d4 a c b d = -d4 a b c d := by
  have h := Matrix.det_permute (Equiv.swap (1 : Fin 4) 2) (Matrix.of ![a, b, c, d])
  have e : (Matrix.of ![a, b, c, d]).submatrix (Equiv.swap (1 : Fin 4) 2) id
      = Matrix.of ![a, c, b, d] := by
    ext i j; fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [e, Equiv.Perm.sign_swap (by decide)] at h
  simpa [d4] using h

theorem d4_swap14 (a b c d : Fin 4 → F) : d4 d b c a = -d4 a b c d := by
  have h := Matrix.det_permute (Equiv.swap (0 : Fin 4) 3) (Matrix.of ![a, b, c, d])
  have e : (Matrix.of ![a, b, c, d]).submatrix (Equiv.swap (0 : Fin 4) 3) id
      = Matrix.of ![d, b, c, a] := by
    ext i j; fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [e, Equiv.Perm.sign_swap (by decide)] at h
  simpa [d4] using h

theorem d4_basis : d4 (Pi.single 0 (1 : F)) (Pi.single 1 1) (Pi.single 2 1) (Pi.single 3 1) = 1 := by
  have : (Matrix.of ![Pi.single 0 (1 : F), Pi.single 1 1, Pi.single 2 1, Pi.single 3 1]
      : Matrix (Fin 4) (Fin 4) F) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [d4, this, det_one]

/-- Independent rows have a nonzero determinant after adding a suitable third row. -/
theorem exists_d4_ne {p z r : Fin 4 → F} (h : LinearIndependent F ![p, z, r]) :
    ∃ w, d4 p z w r ≠ 0 := by
  have hlt : Submodule.span F (Set.range ![p, z, r]) ≠ ⊤ := by
    intro htop
    have h1 := finrank_range_le_card (R := F) (b := ![p, z, r])
    unfold Set.finrank at h1
    rw [htop, finrank_top, Module.finrank_fin_fun] at h1
    simp at h1
  obtain ⟨w, hw⟩ : ∃ w, w ∉ Submodule.span F (Set.range ![p, z, r]) := by
    by_contra hall
    push Not at hall
    exact hlt (eq_top_iff.mpr fun x _ => hall x)
  have hli : LinearIndependent F (Fin.cons w ![p, z, r] : Fin 4 → Fin 4 → F) :=
    linearIndependent_finCons.mpr ⟨h, hw⟩
  have hli' : LinearIndependent F ![p, z, w, r] := by
    have := hli.comp (![1, 2, 0, 3] : Fin 4 → Fin 4) (by decide)
    convert this using 1
    funext i; fin_cases i <;> rfl
  refine ⟨w, ?_⟩
  have hu := (Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of ![p, z, w, r])).mp hli'
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero

theorem mem_span_of_d4 {p z r : Fin 4 → F} (h : LinearIndependent F ![p, z])
    (hd : ∀ w, d4 p z w r = 0) : r ∈ Submodule.span F (Set.range ![p, z]) := by
  by_contra hr
  have hli : LinearIndependent F (Fin.cons r ![p, z] : Fin 3 → Fin 4 → F) :=
    linearIndependent_finCons.mpr ⟨h, hr⟩
  have hli' : LinearIndependent F ![p, z, r] := by
    have := hli.comp (![1, 2, 0] : Fin 3 → Fin 3) (by decide)
    convert this using 1
    funext i; fin_cases i <;> rfl
  obtain ⟨w, hw⟩ := exists_d4_ne hli'
  exact hw (hd w)

variable {E : Type*} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  (q : E →ₗ[F] E →ₗ[F] F)

/-- A totally isotropic subspace has at most half the dimension. -/
theorem iso_bound (hnd : ∀ x, (∀ y, q x y = 0) → x = 0) (T : Submodule F E)
    (hT : ∀ x ∈ T, ∀ y ∈ T, q x y = 0) : 2 * finrank F T ≤ finrank F E := by
  let θ : E →ₗ[F] Module.Dual F E := q
  have hinj : Function.Injective θ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact hnd x fun y => by
      have := congrArg (fun f : Module.Dual F E => f y) hx
      simpa [θ] using this
  have hle : T.map θ ≤ T.dualAnnihilator := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    exact hT x hx w hw
  have h1 := Submodule.finrank_mono hle
  have h2 := LinearEquiv.finrank_eq (Submodule.equivMapOfInjective θ hinj T)
  have h3 := Subspace.finrank_add_finrank_dualAnnihilator_eq T
  omega

/-- Polarization. -/
theorem polar (h2 : (2 : F) ≠ 0) (hsymm : ∀ x y, q x y = q y x) {X : Type*} [AddCommGroup X]
    [Module F X] (L : X →ₗ[F] E) (h : ∀ a, q (L a) (L a) = 0) (a b : X) :
    q (L a) (L b) = 0 := by
  have e := h (a + b)
  simp only [map_add, LinearMap.add_apply, h a, h b, hsymm (L b) (L a)] at e
  have : (2 : F) * q (L a) (L b) = 0 := by linear_combination e
  exact (mul_eq_zero.mp this).resolve_left h2

theorem range_iso (h2 : (2 : F) ≠ 0) (hsymm : ∀ x y, q x y = q y x) {X : Type*}
    [AddCommGroup X] [Module F X] (L : X →ₗ[F] E) (h : ∀ a, q (L a) (L a) = 0) :
    ∀ x ∈ LinearMap.range L, ∀ y ∈ LinearMap.range L, q x y = 0 := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  exact polar q h2 hsymm L h a b

/-! ### Slices -/

/-- Three independent vectors from a subspace and a vector `z`. -/
theorem exists_pair (P : Submodule F (Fin 4 → F)) {z : Fin 4 → F} (hz : z ≠ 0)
    (h3 : 3 ≤ finrank F (P ⊔ Submodule.span F {z} : Submodule F (Fin 4 → F))) :
    ∃ p₁ ∈ P, ∃ p₂ ∈ P, LinearIndependent F ![p₁, p₂, z] := by
  obtain ⟨p₁, hp₁, hp₁z⟩ : ∃ p₁ ∈ P, p₁ ∉ Submodule.span F {z} := by
    by_contra hall
    push Not at hall
    have hle : P ⊔ Submodule.span F {z} ≤ Submodule.span F {z} := sup_le hall le_rfl
    have := (Submodule.finrank_mono hle).trans (finrank_span_le_card ({z} : Set (Fin 4 → F)))
    simp at this
    omega
  obtain ⟨p₂, hp₂, hp₂z⟩ : ∃ p₂ ∈ P, p₂ ∉ Submodule.span F (Set.range ![p₁, z]) := by
    by_contra hall
    push Not at hall
    have hle : P ⊔ Submodule.span F {z} ≤ Submodule.span F (Set.range ![p₁, z]) :=
      sup_le hall (Submodule.span_le.mpr (by
        intro x hx
        rw [Set.mem_singleton_iff.mp hx]
        exact Submodule.subset_span ⟨1, rfl⟩))
    have h1 := finrank_range_le_card (R := F) (b := ![p₁, z])
    unfold Set.finrank at h1
    have := (Submodule.finrank_mono hle).trans h1
    simp at this
    omega
  have hz1 : LinearIndependent F (Fin.cons z ![] : Fin 1 → Fin 4 → F) :=
    linearIndependent_finCons.mpr ⟨linearIndependent_empty_type, by simpa using hz⟩
  have h2 : LinearIndependent F (Fin.cons p₁ ![z] : Fin 2 → Fin 4 → F) :=
    linearIndependent_finCons.mpr ⟨hz1, by simpa using hp₁z⟩
  have h3' : LinearIndependent F (Fin.cons p₂ ![p₁, z] : Fin 3 → Fin 4 → F) :=
    linearIndependent_finCons.mpr ⟨h2, hp₂z⟩
  refine ⟨p₁, hp₁, p₂, hp₂, ?_⟩
  have := h3'.comp (![1, 0, 2] : Fin 3 → Fin 3) (by decide)
  convert this using 1
  funext i; fin_cases i <;> rfl

variable (h2 : (2 : F) ≠ 0) (hsymm : ∀ x y, q x y = q y x)
  (hnd : ∀ x, (∀ y, q x y = 0) → x = 0) (hE : finrank F E ≤ 5)

include h2 hsymm hnd hE in
/-- **The slice lemma.** -/
theorem slice (X Y : (Fin 4 → F) →ₗ[F] (Fin 4 → F) →ₗ[F] E)
    (hiso : ∀ z y y', q (X y z + Y y' z) (X y z + Y y' z) = 0)
    (hdep : ∀ z y₁ y₄, X y₁ z = 0 → Y y₄ z = 0 → ∀ w, d4 y₁ z w y₄ = 0)
    {z : Fin 4 → F} (hz : z ≠ 0) :
    X z z = 0 ∧ finrank F (LinearMap.range (X.flip z)) = 2 ∧
      LinearMap.range (Y.flip z) ≤ LinearMap.range (X.flip z) := by
  set G : ((Fin 4 → F) × (Fin 4 → F)) →ₗ[F] E := (X.flip z).coprod (Y.flip z) with hG
  have hGiso := range_iso q h2 hsymm G (fun a => hiso z a.1 a.2)
  have hGdim : finrank F (LinearMap.range G) ≤ 2 := by
    have := iso_bound q hnd _ hGiso
    omega
  have hXG : LinearMap.range (X.flip z) ≤ LinearMap.range G := by
    rintro _ ⟨y, rfl⟩; exact ⟨(y, 0), by simp [hG]⟩
  have hYG : LinearMap.range (Y.flip z) ≤ LinearMap.range G := by
    rintro _ ⟨y, rfl⟩; exact ⟨(0, y), by simp [hG]⟩
  set P := LinearMap.ker (X.flip z) with hP
  set R := LinearMap.ker (Y.flip z) with hR
  have hV : finrank F (Fin 4 → F) = 4 := Module.finrank_fin_fun F
  have hPd : finrank F (LinearMap.range (X.flip z)) + finrank F P = finrank F (Fin 4 → F) :=
    LinearMap.finrank_range_add_finrank_ker (X.flip z)
  have hRd : finrank F (LinearMap.range (Y.flip z)) + finrank F R = finrank F (Fin 4 → F) :=
    LinearMap.finrank_range_add_finrank_ker (Y.flip z)
  have hXd := Submodule.finrank_mono hXG
  have hYd := Submodule.finrank_mono hYG
  rw [hV] at hPd hRd
  -- no two vectors of `P` are independent together with `z`
  have hno : ¬ ∃ p₁ ∈ P, ∃ p₂ ∈ P, LinearIndependent F ![p₁, p₂, z] := by
    rintro ⟨p₁, hp₁, p₂, hp₂, hli⟩
    have hli1 : LinearIndependent F ![p₁, z] := by
      have := hli.comp (![0, 2] : Fin 2 → Fin 3) (by decide)
      convert this using 1; funext i; fin_cases i <;> rfl
    have hli2 : LinearIndependent F ![p₂, z] := by
      have := hli.comp (![1, 2] : Fin 2 → Fin 3) (by decide)
      convert this using 1; funext i; fin_cases i <;> rfl
    have hRz : R ≤ Submodule.span F {z} := by
      intro r hr
      have m1 := mem_span_of_d4 hli1 (hdep z p₁ r hp₁ hr)
      have m2 := mem_span_of_d4 hli2 (hdep z p₂ r hp₂ hr)
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp m1
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp m2
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at ha hc
      have hv : a 0 • p₁ + (-c 0) • p₂ + (a 1 - c 1) • z = 0 := by
        linear_combination (norm := module) ha - hc
      have hzero := Fintype.linearIndependent_iff.mp hli ![a 0, -c 0, a 1 - c 1] (by
        simpa [Fin.sum_univ_three] using hv)
      have ha0 : a 0 = 0 := by simpa using hzero 0
      rw [← ha, ha0, zero_smul, zero_add]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z)
    have := (Submodule.finrank_mono hRz).trans (finrank_span_le_card ({z} : Set (Fin 4 → F)))
    simp at this
    omega
  have hzP : z ∈ P := by
    by_contra hzP
    apply hno
    apply exists_pair P hz
    have hinf : P ⊓ Submodule.span F {z} = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨hxP, hxz⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxz
      by_cases ha : a = 0
      · simp [ha]
      · exact absurd (by simpa [ha] using P.smul_mem a⁻¹ hxP) hzP
    have e := Submodule.finrank_sup_add_finrank_inf_eq P (Submodule.span F {z})
    rw [hinf, finrank_bot, finrank_span_singleton hz] at e
    omega
  have hPle : finrank F P ≤ 2 := by
    by_contra hlt
    apply hno
    apply exists_pair P hz
    have := Submodule.finrank_mono (le_sup_left : P ≤ P ⊔ Submodule.span F {z})
    omega
  have hXeq : LinearMap.range (X.flip z) = LinearMap.range G :=
    Submodule.eq_of_le_of_finrank_le hXG (by omega)
  refine ⟨by simpa [hP] using hzP, by omega, hXeq ▸ hYG⟩

/-! ### Plücker -/

/-- `q(X(v₀, v₁), X(v₂, v₃))` as an alternating `4`-form. -/
def plq (X : (Fin 4 → F) →ₗ[F] (Fin 4 → F) →ₗ[F] E) (halt : ∀ y, X y y = 0)
    (hiso : ∀ y y' z, q (X y z) (X y' z) = 0) :
    (Fin 4 → F) [⋀^Fin 4]→ₗ[F] F where
  toFun v := q (X (v 0) (v 1)) (X (v 2) (v 3))
  map_update_add' := by
    intro inst m i x y
    obtain rfl : inst = instDecidableEqFin 4 := Subsingleton.elim _ _
    fin_cases i <;> simp
  map_update_smul' := by
    intro inst m i s x
    obtain rfl : inst = instDecidableEqFin 4 := Subsingleton.elim _ _
    fin_cases i <;> simp
  map_eq_zero_of_eq' := by
    have hanti : ∀ y z, X z y = -(X y z) := fun y z => by
      have e := halt (y + z)
      simp only [map_add, LinearMap.add_apply, halt y, halt z, zero_add, add_zero] at e
      linear_combination (norm := module) e
    have h02 : ∀ a b c, q (X c a) (X c b) = 0 := fun a b c => by
      simp only [hanti a c, hanti b c, map_neg, LinearMap.neg_apply, neg_neg]; exact hiso _ _ _
    have h03 : ∀ a b c, q (X c a) (X b c) = 0 := fun a b c => by
      simp only [hanti a c, map_neg, LinearMap.neg_apply, neg_eq_zero]; exact hiso _ _ _
    have h12 : ∀ a b c, q (X a c) (X c b) = 0 := fun a b c => by
      simp only [hanti b c, map_neg, neg_eq_zero]; exact hiso _ _ _
    intro v i j hij hne
    show q (X (v 0) (v 1)) (X (v 2) (v 3)) = 0
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hne) <;>
      simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue] at hij <;>
      rw [hij] <;> simp [halt, hiso, h02, h03, h12]

include h2 hsymm hnd hE in
/-- **Plücker.** If `X` is alternating and `X(·, z)` has totally isotropic image for every
`z`, then the whole image of `X` is totally isotropic. -/
theorem plucker (X : (Fin 4 → F) →ₗ[F] (Fin 4 → F) →ₗ[F] E) (halt : ∀ y, X y y = 0)
    (hiso : ∀ y y' z, q (X y z) (X y' z) = 0) (y z y' z' : Fin 4 → F) :
    q (X y z) (X y' z') = 0 := by
  set f := plq q X halt hiso with hf
  have hfv : ∀ a b a' b', q (X a b) (X a' b') = f ![a, b, a', b'] := fun _ _ _ _ => rfl
  set bs := Pi.basisFun F (Fin 4) with hbs
  set c := f bs with hc
  suffices hc0 : c = 0 by
    have h := AlternatingMap.eq_smul_basis_det bs f
    rw [← hc, hc0, zero_smul] at h
    rw [hfv, h]; rfl
  by_contra hc0
  set e : Fin 4 → Fin 4 → F := fun i => Pi.single i 1 with he
  have hbe : (⇑bs : Fin 4 → Fin 4 → F) = ![e 0, e 1, e 2, e 3] := by
    funext i; fin_cases i <;> simp [hbs, he]
  have v0 : f ![e 0, e 1, e 2, e 3] = c := by rw [hc, ← hbe]
  have v1 : f ![e 0, e 2, e 1, e 3] = -c := by
    have := f.map_swap (⇑bs) (i := 1) (j := 2) (by decide)
    rw [← hc] at this
    rw [← this]; congr 1; funext i; fin_cases i <;> simp [hbs, he, Equiv.swap_apply_def]
  have v2 : f ![e 0, e 3, e 1, e 2] = c := by
    have h1 := f.map_swap (⇑bs) (i := 2) (j := 3) (by decide)
    have h2 := f.map_swap (⇑bs ∘ Equiv.swap (2 : Fin 4) 3) (i := 1) (j := 2) (by decide)
    rw [h1, ← hc, neg_neg] at h2
    rw [← h2]; congr 1; funext i; fin_cases i <;> simp [hbs, he, Equiv.swap_apply_def]
  have rep : ∀ v : Fin 4 → Fin 4 → F, ∀ i j : Fin 4, v i = v j → i ≠ j → f v = 0 :=
    fun v i j hij hne => f.map_eq_zero_of_eq v hij hne
  set u : Fin 3 → E := ![X (e 0) (e 1), X (e 0) (e 2), X (e 0) (e 3)] with hu
  set w : Fin 3 → E := ![X (e 2) (e 3), X (e 1) (e 3), X (e 1) (e 2)] with hw
  have hoff : ∀ i j : Fin 3, i ≠ j → q (u i) (w j) = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;>
      simp only [hu, hw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
      rw [hfv] <;>
      first
      | (refine rep _ 1 2 ?_ (by decide); rfl)
      | (refine rep _ 1 3 ?_ (by decide); rfl)
  have hdiag : ∀ j : Fin 3, q (u j) (w j) ≠ 0 := by
    intro j
    fin_cases j <;>
      simp only [hu, hw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
      rw [hfv]
    · rw [v0]; exact hc0
    · rw [v1]; exact neg_ne_zero.mpr hc0
    · rw [v2]; exact hc0
  have hli : LinearIndependent F u := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have e1 := congrArg (fun x => q x (w j)) hg
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      map_zero, LinearMap.zero_apply] at e1
    rw [Finset.sum_eq_single j (fun i _ hij => by rw [hoff i j hij, mul_zero]) (by simp)] at e1
    exact (mul_eq_zero.mp e1).resolve_right (hdiag j)
  have hiso3 : ∀ x ∈ Submodule.span F (Set.range u), ∀ y ∈ Submodule.span F (Set.range u),
      q x y = 0 := by
    have hpair : ∀ i j, q (u i) (u j) = 0 := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp only [hu, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
        rw [hfv] <;> (refine rep _ 0 2 ?_ (by decide); rfl)
    intro x hx y hy
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hx
    obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hy
    simp [map_sum, hpair]
  have := iso_bound q hnd _ hiso3
  rw [finrank_span_eq_card hli, Fintype.card_fin] at this
  omega

/-! ### The main lemma -/

include h2 hsymm hnd hE in
/-- **`s_min = 6`.**  No bilinear map into a nondegenerate quadratic space of dimension `≤ 5`
represents `κ · det(y₁, z₂, z₃, y₄)`, `κ ≠ 0`. -/
theorem no_rep (Ψ : ((Fin 4 → F) × (Fin 4 → F)) →ₗ[F] ((Fin 4 → F) × (Fin 4 → F)) →ₗ[F] E)
    {κ : F} (hκ : κ ≠ 0)
    (H : ∀ y₁ y₄ z₂ z₃, q (Ψ (y₁, y₄) (z₂, z₃)) (Ψ (y₁, y₄) (z₂, z₃)) = κ * d4 y₁ z₂ z₃ y₄) :
    False := by
  -- the four components
  set A := (Ψ.comp (LinearMap.inl F _ _)).compl₂ (LinearMap.inl F _ _) with hA
  set B := (Ψ.comp (LinearMap.inl F _ _)).compl₂ (LinearMap.inr F _ _) with hB
  set C := (Ψ.comp (LinearMap.inr F _ _)).compl₂ (LinearMap.inl F _ _) with hC
  set D := (Ψ.comp (LinearMap.inr F _ _)).compl₂ (LinearMap.inr F _ _) with hD
  have hΨ : ∀ y₁ y₄ z₂ z₃, Ψ (y₁, y₄) (z₂, z₃) = A y₁ z₂ + B y₁ z₃ + C y₄ z₂ + D y₄ z₃ := by
    intro y₁ y₄ z₂ z₃
    have e1 : ((y₁, y₄) : (Fin 4 → F) × (Fin 4 → F)) = (y₁, 0) + (0, y₄) := by simp
    have e2 : ((z₂, z₃) : (Fin 4 → F) × (Fin 4 → F)) = (z₂, 0) + (0, z₃) := by simp
    rw [e1, e2]
    simp only [map_add, LinearMap.add_apply, hA, hB, hC, hD, LinearMap.compl₂_apply,
      LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply]
    abel
  have H' : ∀ y₁ y₄ z₂ z₃, q (A y₁ z₂ + B y₁ z₃ + C y₄ z₂ + D y₄ z₃)
      (A y₁ z₂ + B y₁ z₃ + C y₄ z₂ + D y₄ z₃) = κ * d4 y₁ z₂ z₃ y₄ := fun y₁ y₄ z₂ z₃ => by
    rw [← hΨ]; exact H y₁ y₄ z₂ z₃
  -- isotropy of slices
  have hAC : ∀ z y y', q (A y z + C y' z) (A y z + C y' z) = 0 := fun z y y' => by
    have := H' y y' z 0
    simpa [d4_zero3] using this
  have hCA : ∀ z y y', q (C y z + A y' z) (C y z + A y' z) = 0 := fun z y y' => by
    rw [add_comm]; exact hAC z y' y
  have hBD : ∀ z y y', q (B y z + D y' z) (B y z + D y' z) = 0 := fun z y y' => by
    have := H' y y' 0 z
    simpa [d4_zero2] using this
  have hDB : ∀ z y y', q (D y z + B y' z) (D y z + B y' z) = 0 := fun z y y' => by
    rw [add_comm]; exact hBD z y' y
  have hAA : ∀ y y' z, q (A y z) (A y' z) = 0 := fun y y' z =>
    polar q h2 hsymm (A.flip z) (fun a => by simpa using hAC z a 0) y y'
  have hBB : ∀ y y' z, q (B y z) (B y' z) = 0 := fun y y' z =>
    polar q h2 hsymm (B.flip z) (fun a => by simpa using hBD z a 0) y y'
  have hCC : ∀ y y' z, q (C y z) (C y' z) = 0 := fun y y' z =>
    polar q h2 hsymm (C.flip z) (fun a => by simpa using hAC z 0 a) y y'
  have hDD : ∀ y y' z, q (D y z) (D y' z) = 0 := fun y y' z =>
    polar q h2 hsymm (D.flip z) (fun a => by simpa using hBD z 0 a) y y'
  -- `q(A(y, z), B(y, z')) = 0` and the main identity
  have hAB : ∀ y z z', q (A y z) (B y z') = 0 := fun y z z' => by
    have e := H' y 0 z z'
    simp only [map_zero, LinearMap.zero_apply, add_zero, d4_zero4, mul_zero, map_add,
      LinearMap.add_apply, hAA y y z, hBB y y z', zero_add, hsymm (B y z') (A y z)] at e
    have : (2 : F) * q (A y z) (B y z') = 0 := by linear_combination e
    exact (mul_eq_zero.mp this).resolve_left h2
  have hCD : ∀ y z z', q (C y z) (D y z') = 0 := fun y z z' => by
    have e := H' 0 y z z'
    simp only [map_zero, LinearMap.zero_apply, zero_add, d4_zero1, mul_zero, map_add,
      LinearMap.add_apply, hCC y y z, hDD y y z', add_zero, hsymm (D y z') (C y z)] at e
    have : (2 : F) * q (C y z) (D y z') = 0 := by linear_combination e
    exact (mul_eq_zero.mp this).resolve_left h2
  have hmain : ∀ y₁ y₄ z₂ z₃, 2 * (q (A y₁ z₂) (D y₄ z₃) + q (B y₁ z₃) (C y₄ z₂))
      = κ * d4 y₁ z₂ z₃ y₄ := fun y₁ y₄ z₂ z₃ => by
    rw [← H' y₁ y₄ z₂ z₃]
    have hAC' : q (A y₁ z₂) (C y₄ z₂) = 0 := by
      have := polar q h2 hsymm ((A.flip z₂).coprod (C.flip z₂)) (fun a => by
        simpa using hAC z₂ a.1 a.2) (y₁, 0) (0, y₄)
      simpa using this
    have hBD' : q (B y₁ z₃) (D y₄ z₃) = 0 := by
      have := polar q h2 hsymm ((B.flip z₃).coprod (D.flip z₃)) (fun a => by
        simpa using hBD z₃ a.1 a.2) (y₁, 0) (0, y₄)
      simpa using this
    simp only [map_add, LinearMap.add_apply]
    rw [hsymm (B y₁ z₃) (A y₁ z₂), hsymm (C y₄ z₂) (A y₁ z₂), hsymm (D y₄ z₃) (A y₁ z₂),
      hsymm (C y₄ z₂) (B y₁ z₃), hsymm (D y₄ z₃) (B y₁ z₃), hsymm (D y₄ z₃) (C y₄ z₂),
      hAA, hBB, hCC, hDD, hAB, hCD, hAC', hBD']
    ring
  -- dependencies
  have dAC : ∀ z y₁ y₄, A y₁ z = 0 → C y₄ z = 0 → ∀ w, d4 y₁ z w y₄ = 0 := by
    intro z y₁ y₄ h1 h4 w
    have := hmain y₁ y₄ z w
    rw [h1, h4, map_zero, LinearMap.zero_apply, map_zero, add_zero, mul_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hκ
  have dCA : ∀ z y₄ y₁, C y₄ z = 0 → A y₁ z = 0 → ∀ w, d4 y₄ z w y₁ = 0 := by
    intro z y₄ y₁ h4 h1 w
    rw [d4_swap14, dAC z y₁ y₄ h1 h4 w, neg_zero]
  have dBD : ∀ z y₁ y₄, B y₁ z = 0 → D y₄ z = 0 → ∀ w, d4 y₁ z w y₄ = 0 := by
    intro z y₁ y₄ h1 h4 w
    have := hmain y₁ y₄ w z
    rw [h1, h4, map_zero, map_zero, LinearMap.zero_apply, add_zero, mul_zero] at this
    rw [d4_swap23, (mul_eq_zero.mp this.symm).resolve_left hκ, neg_zero]
  have dDB : ∀ z y₄ y₁, D y₄ z = 0 → B y₁ z = 0 → ∀ w, d4 y₄ z w y₁ = 0 := by
    intro z y₄ y₁ h4 h1 w
    rw [d4_swap14, dBD z y₁ y₄ h1 h4 w, neg_zero]
  have sAC := fun z (hz : z ≠ 0) => slice q h2 hsymm hnd hE A C hAC dAC hz
  have sCA := fun z (hz : z ≠ 0) => slice q h2 hsymm hnd hE C A hCA dCA hz
  have sBD := fun z (hz : z ≠ 0) => slice q h2 hsymm hnd hE B D hBD dBD hz
  have sDB := fun z (hz : z ≠ 0) => slice q h2 hsymm hnd hE D B hDB dDB hz
  have altA : ∀ y, A y y = 0 := fun y => by
    by_cases hy : y = 0
    · simp [hy]
    · exact (sAC y hy).1
  have altB : ∀ y, B y y = 0 := fun y => by
    by_cases hy : y = 0
    · simp [hy]
    · exact (sBD y hy).1
  have antiA : ∀ y z, A z y = -(A y z) := fun y z => by
    have e := altA (y + z)
    simp only [map_add, LinearMap.add_apply, altA y, altA z, zero_add, add_zero] at e
    linear_combination (norm := module) e
  have antiB : ∀ y z, B z y = -(B y z) := fun y z => by
    have e := altB (y + z)
    simp only [map_add, LinearMap.add_apply, altB y, altB z, zero_add, add_zero] at e
    linear_combination (norm := module) e
  have plA := plucker q h2 hsymm hnd hE A altA hAA
  have plB := plucker q h2 hsymm hnd hE B altB hBB
  -- the images `M` of `A` and `N` of `B`
  set e₀ : Fin 4 → F := Pi.single 0 1 with he₀
  have he₀ne : e₀ ≠ 0 := by
    intro h; have := congrFun h 0; simp [he₀] at this
  -- every value of `A` and `C` lies in the image of `A(·, e₀)`, likewise for `B, D`
  have memA : ∀ z, z ≠ 0 → LinearMap.range (A.flip z) = LinearMap.range (A.flip e₀) := by
    intro z hz
    -- both are `2`-dimensional subspaces of the totally isotropic span of all values of `A`
    set TA := LinearMap.range (A.flip z) ⊔ LinearMap.range (A.flip e₀) with hTA
    have hiso : ∀ x ∈ TA, ∀ y ∈ TA, q x y = 0 := by
      intro x hx y hy
      obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy
      obtain ⟨a₁, rfl⟩ := hx₁; obtain ⟨a₂, rfl⟩ := hx₂
      obtain ⟨b₁, rfl⟩ := hy₁; obtain ⟨b₂, rfl⟩ := hy₂
      simp only [LinearMap.flip_apply, map_add, LinearMap.add_apply, plA]
      ring
    have hT := iso_bound q hnd TA hiso
    have h1 := (sAC z hz).2.1
    have h2' := (sAC e₀ he₀ne).2.1
    have e1 : LinearMap.range (A.flip z) = TA :=
      Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)
    have e2 : LinearMap.range (A.flip e₀) = TA :=
      Submodule.eq_of_le_of_finrank_le le_sup_right (by omega)
    rw [e1, e2]
  have memB : ∀ z, z ≠ 0 → LinearMap.range (B.flip z) = LinearMap.range (B.flip e₀) := by
    intro z hz
    set TB := LinearMap.range (B.flip z) ⊔ LinearMap.range (B.flip e₀) with hTB
    have hiso : ∀ x ∈ TB, ∀ y ∈ TB, q x y = 0 := by
      intro x hx y hy
      obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy
      obtain ⟨a₁, rfl⟩ := hx₁; obtain ⟨a₂, rfl⟩ := hx₂
      obtain ⟨b₁, rfl⟩ := hy₁; obtain ⟨b₂, rfl⟩ := hy₂
      simp only [LinearMap.flip_apply, map_add, LinearMap.add_apply, plB]
      ring
    have hT := iso_bound q hnd TB hiso
    have h1 := (sBD z hz).2.1
    have h2' := (sBD e₀ he₀ne).2.1
    have e1 : LinearMap.range (B.flip z) = TB :=
      Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)
    have e2 : LinearMap.range (B.flip e₀) = TB :=
      Submodule.eq_of_le_of_finrank_le le_sup_right (by omega)
    rw [e1, e2]
  set M := LinearMap.range (A.flip e₀) with hM
  set N := LinearMap.range (B.flip e₀) with hN
  have hAM : ∀ y z, A y z ∈ M := fun y z => by
    by_cases hz : z = 0
    · simp [hz]
    · rw [← memA z hz]; exact ⟨y, rfl⟩
  have hCM : ∀ y z, C y z ∈ M := fun y z => by
    by_cases hz : z = 0
    · simp [hz]
    · rw [← memA z hz]; exact (sAC z hz).2.2 ⟨y, rfl⟩
  have hBN : ∀ y z, B y z ∈ N := fun y z => by
    by_cases hz : z = 0
    · simp [hz]
    · rw [← memB z hz]; exact ⟨y, rfl⟩
  have hDN : ∀ y z, D y z ∈ N := fun y z => by
    by_cases hz : z = 0
    · simp [hz]
    · rw [← memB z hz]; exact (sBD z hz).2.2 ⟨y, rfl⟩
  -- `M ⊥ N`
  have hMN : ∀ x ∈ M, ∀ y ∈ N, q x y = 0 := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    simp only [LinearMap.flip_apply, antiA e₀ a, antiB e₀ b, map_neg, LinearMap.neg_apply, neg_neg]
    exact hAB e₀ a b
  have hzero := hmain e₀ (Pi.single 3 1) (Pi.single 1 1) (Pi.single 2 1)
  rw [hMN _ (hAM _ _) _ (hDN _ _), hsymm, hMN _ (hCM _ _) _ (hBN _ _), add_zero, mul_zero,
    he₀, d4_basis, mul_one] at hzero
  exact hκ hzero.symm

end PermN.Smin
