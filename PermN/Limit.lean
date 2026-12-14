/-
A limit lemma for kernels of polynomial matrices.

Let `A(t)` be a matrix of polynomials whose rank is at most `c` at every `t ≠ 0`.
Then the vectors `Y(0)`, for polynomial vectors `Y` with `A · Y = 0`, form a subspace of
codimension at most `c`.  The proof is a dimension count over the base field: polynomial
vectors of degree `< m` in the kernel form a space of dimension at least `m N - c (m + e + 1)`
and at most `m · dim Y₀`.
-/
import Mathlib

open Polynomial Module

set_option linter.unusedSectionVars false

noncomputable section

namespace PermN

variable {F : Type*} [Field F] {σ κ : Type*} [Fintype σ] [Fintype κ]

/-- The matrix `A`, evaluated at `t`, as a linear map. -/
def Amap (A : κ → σ → F[X]) (t : F) : (σ → F) →ₗ[F] (κ → F) where
  toFun y k := ∑ s, (A k s).eval t * y s
  map_add' y y' := by
    funext k
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a y := by
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring

/-- The matrix `A` acting on polynomial vectors. -/
def Gmap (A : κ → σ → F[X]) : (σ → F[X]) →ₗ[F] (κ → F[X]) where
  toFun Y k := ∑ s, A k s * Y s
  map_add' Y Y' := by
    funext k
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a Y := by
    funext k
    simp [Finset.smul_sum]

/-- The constant coefficient of a polynomial vector. -/
def ev0 : (σ → F[X]) →ₗ[F] (σ → F) where
  toFun Y s := (Y s).coeff 0
  map_add' Y Y' := by funext s; simp
  map_smul' a Y := by funext s; simp

/-- Evaluation of a polynomial vector at `t`. -/
def evAt (t : F) : (σ → F[X]) →ₗ[F] (σ → F) where
  toFun Y s := (Y s).eval t
  map_add' Y Y' := by funext s; simp
  map_smul' a Y := by funext s; simp

/-- The polynomial vector with the given coefficient vectors. -/
def polyOf (m : ℕ) : (Fin m → σ → F) →ₗ[F] (σ → F[X]) where
  toFun y s := ∑ j : Fin m, C (y j s) * X ^ (j : ℕ)
  map_add' y y' := by
    funext s
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' a y := by
    funext s
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, map_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eq_C_mul, mul_assoc]

theorem polyOf_succ (m : ℕ) (y : Fin (m + 1) → σ → F) (s : σ) :
    polyOf (m + 1) y s = C (y 0 s) + X * polyOf m (fun j => y j.succ) s := by
  simp only [polyOf, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_succ, Fin.val_zero, pow_zero,
    mul_one, Fin.val_succ, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem natDegree_polyOf_le (m : ℕ) (y : Fin m → σ → F) (s : σ) :
    (polyOf m y s).natDegree ≤ m := by
  simp only [polyOf, LinearMap.coe_mk, AddHom.coe_mk]
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans j.isLt.le

/-- Coefficient vectors of the polynomial vectors of degree `< m` in the kernel. -/
def Km (A : κ → σ → F[X]) (m : ℕ) : Submodule F (Fin m → σ → F) :=
  LinearMap.ker ((Gmap A).comp (polyOf m))

/-- The values at `0` of the polynomial vectors in the kernel. -/
def Y0 (A : κ → σ → F[X]) : Submodule F (σ → F) := (LinearMap.ker (Gmap A)).map ev0

theorem finrank_Km_le (A : κ → σ → F[X]) (m : ℕ) :
    finrank F (Km A m) ≤ m * finrank F (Y0 A) := by
  induction m with
  | zero =>
    have h := Submodule.finrank_le (Km A 0)
    have h0 : finrank F (Fin 0 → σ → F) = 0 := Module.finrank_zero_of_subsingleton
    omega
  | succ m ih =>
    have hmem : ∀ y : Km A (m + 1), (y : Fin (m + 1) → σ → F) 0 ∈ Y0 A := by
      intro y
      refine ⟨polyOf (m + 1) y.1, y.2, ?_⟩
      funext s
      simp [ev0, polyOf_succ]
    let φ : Km A (m + 1) →ₗ[F] Y0 A :=
      LinearMap.codRestrict (Y0 A) ((LinearMap.proj 0).comp (Km A (m + 1)).subtype) hmem
    have htail : ∀ v : LinearMap.ker φ,
        (fun j : Fin m => ((v : Km A (m + 1)) : Fin (m + 1) → σ → F) j.succ) ∈ Km A m := by
      intro v
      have h0 : ((v : Km A (m + 1)) : Fin (m + 1) → σ → F) 0 = 0 := by
        have := LinearMap.mem_ker.mp v.2
        exact congrArg Subtype.val this
      have hk : (Gmap A) (polyOf (m + 1) (v : Km A (m + 1)).1) = 0 := (v : Km A (m + 1)).2
      rw [Km, LinearMap.mem_ker]
      funext k
      have hkk := congrFun hk k
      simp only [Gmap, LinearMap.coe_mk, AddHom.coe_mk, polyOf_succ, h0, Pi.zero_apply, map_zero,
        zero_add] at hkk
      have : X * ∑ s, A k s * polyOf m (fun j => (v : Km A (m + 1)).1 j.succ) s = 0 := by
        rw [Finset.mul_sum, ← hkk]
        refine Finset.sum_congr rfl fun s _ => ?_
        ring
      exact (mul_eq_zero.mp this).resolve_left X_ne_zero
    let ψ : LinearMap.ker φ →ₗ[F] Km A m :=
      LinearMap.codRestrict (Km A m)
        ((LinearMap.funLeft F (σ → F) Fin.succ).comp
          ((Km A (m + 1)).subtype.comp (LinearMap.ker φ).subtype)) htail
    have hψ : Function.Injective ψ := by
      intro v w hvw
      have h0v : ((v : Km A (m + 1)) : Fin (m + 1) → σ → F) 0 = 0 :=
        congrArg Subtype.val (LinearMap.mem_ker.mp v.2)
      have h0w : ((w : Km A (m + 1)) : Fin (m + 1) → σ → F) 0 = 0 :=
        congrArg Subtype.val (LinearMap.mem_ker.mp w.2)
      have ht : ∀ j : Fin m, ((v : Km A (m + 1)) : Fin (m + 1) → σ → F) j.succ
          = ((w : Km A (m + 1)) : Fin (m + 1) → σ → F) j.succ := by
        intro j
        have := congrArg (fun u : Km A m => (u : Fin m → σ → F) j) hvw
        exact this
      apply Subtype.ext
      apply Subtype.ext
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · rw [h0v, h0w]
      · exact ht j
    have r1 := LinearMap.finrank_range_add_finrank_ker φ
    have r2 := Submodule.finrank_le (LinearMap.range φ)
    have r3 := LinearMap.finrank_le_finrank_of_injective hψ
    rw [Nat.succ_mul]
    omega

theorem card_le_Km [Infinite F] (A : κ → σ → F[X]) (c e : ℕ)
    (he : ∀ k s, (A k s).natDegree ≤ e)
    (hrank : ∀ t : F, t ≠ 0 → finrank F (LinearMap.range (Amap A t)) ≤ c) (m : ℕ) :
    m * Fintype.card σ ≤ finrank F (Km A m) + c * (m + e + 1) := by
  classical
  obtain ⟨T0, hT0⟩ := Infinite.exists_subset_card_eq F (m + e + 2)
  have hcard : m + e + 1 ≤ (T0.erase 0).card := by
    have := Finset.pred_card_le_card_erase (s := T0) (a := (0 : F))
    omega
  obtain ⟨T, hTsub, hT⟩ := Finset.exists_subset_card_eq hcard
  have hT0' : ∀ t ∈ T, t ≠ 0 := fun t ht => (Finset.mem_erase.mp (hTsub ht)).1
  let Ei : (i : T) → (Fin m → σ → F) →ₗ[F] LinearMap.range (Amap A i.1) := fun i =>
    (Amap A i.1).rangeRestrict.comp ((evAt i.1).comp (polyOf m))
  let E : (Fin m → σ → F) →ₗ[F] ((i : T) → LinearMap.range (Amap A i.1)) := LinearMap.pi Ei
  have hker : LinearMap.ker E ≤ Km A m := by
    intro y hy
    rw [Km, LinearMap.mem_ker]
    funext k
    have hy' : ∀ i : T, Amap A i.1 (evAt i.1 (polyOf m y)) = 0 := by
      intro i
      have := congrFun (LinearMap.mem_ker.mp hy) i
      exact congrArg Subtype.val this
    show ∑ s, A k s * polyOf m y s = 0
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero T
    · have hnd : (∑ s, A k s * polyOf m y s).natDegree ≤ e + m :=
        natDegree_sum_le_of_forall_le _ _ fun s _ =>
          natDegree_mul_le_of_le (he k s) (natDegree_polyOf_le m y s)
      refine lt_of_le_of_lt degree_le_natDegree ?_
      rw [hT]
      exact_mod_cast (by omega : (∑ s, A k s * polyOf m y s).natDegree < m + e + 1)
    · intro t ht
      have := congrFun (hy' ⟨t, ht⟩) k
      simp only [Amap, evAt, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
      rw [eval_finsetSum]
      simpa [eval_mul] using this
  have r1 := LinearMap.finrank_range_add_finrank_ker E
  have r2 := Submodule.finrank_le (LinearMap.range E)
  have r3 := Submodule.finrank_mono hker
  have r4 : finrank F ((i : T) → LinearMap.range (Amap A i.1)) ≤ c * (m + e + 1) := by
    rw [Module.finrank_pi_fintype]
    calc ∑ i : T, finrank F (LinearMap.range (Amap A i.1))
        ≤ ∑ _i : T, c := Finset.sum_le_sum fun i _ => hrank i.1 (hT0' i.1 i.2)
      _ = c * (m + e + 1) := by
          simp [hT, Nat.mul_comm]
  have r5 : finrank F (Fin m → σ → F) = m * Fintype.card σ := by
    simp [Module.finrank_pi_fintype]
  omega

/-- **Limit lemma.**  If `A(t)` has rank at most `c` for all `t ≠ 0`, then there is a subspace
of codimension at most `c` each of whose vectors is the value at `0` of a polynomial vector in
the kernel of `A`. -/
theorem limit_kernel [Infinite F] (A : κ → σ → F[X]) (c : ℕ)
    (hrank : ∀ t : F, t ≠ 0 → finrank F (LinearMap.range (Amap A t)) ≤ c) :
    ∃ Y : Submodule F (σ → F), Fintype.card σ ≤ c + finrank F Y ∧
      ∀ y ∈ Y, ∃ Yp : σ → F[X], (∀ s, (Yp s).eval 0 = y s) ∧ ∀ k, ∑ s, A k s * Yp s = 0 := by
  refine ⟨Y0 A, ?_, ?_⟩
  · let e : ℕ := Finset.univ.sup fun ks : κ × σ => (A ks.1 ks.2).natDegree
    have he : ∀ k s, (A k s).natDegree ≤ e := fun k s =>
      Finset.le_sup (f := fun ks : κ × σ => (A ks.1 ks.2).natDegree) (Finset.mem_univ (k, s))
    set m : ℕ := c * (e + 1) + 1 with hm
    have s1 := card_le_Km A c e he hrank m
    have s2 := finrank_Km_le A m
    by_contra hlt
    have h3 : c + finrank F (Y0 A) + 1 ≤ Fintype.card σ := by omega
    have h4 := Nat.mul_le_mul_left m h3
    have h5 : m * (c + finrank F (Y0 A) + 1) = c * m + m * finrank F (Y0 A) + m := by ring
    have h6 : c * (m + e + 1) = c * m + c * (e + 1) := by ring
    omega
  · rintro y ⟨Yp, hYp, rfl⟩
    refine ⟨Yp, fun s => ?_, fun k => ?_⟩
    · rw [← coeff_zero_eq_eval_zero]; rfl
    · exact congrFun (LinearMap.mem_ker.mp hYp) k

end PermN

end
