/-
Schur normal form for a homogeneous function on a vector space: a regular determinantal
representation of size `m` of a function `f` with `f (t • X) = t ^ d * f X` yields linear
maps `b, c, D` with `h = m - 1`, `b Dᵏ c = 0` for `k < d - 2` and `b Dᵈ⁻² c = f`.
-/
import PermN.Schur

open Matrix Polynomial

namespace PermN

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

/-- The Schur data attached to a regular determinantal representation of a function `f`
that is homogeneous of degree `d`. -/
structure SchurDataV (f : V → F) (d : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] where
  b : V →ₗ[F] (ι → F)
  c : V →ₗ[F] (ι → F)
  D : V →ₗ[F] Matrix ι ι F
  hlow : ∀ k, k + 2 < d → ∀ X, b X ⬝ᵥ ((D X) ^ k *ᵥ c X) = 0
  htop : ∀ X, b X ⬝ᵥ ((D X) ^ (d - 2) *ᵥ c X) = f X

/-- The Schur data from a rank normal form `P * A₀ * Q = diag(0, 1, …, 1)`, with explicit
formulas for `b`, `c` and `D`. -/
theorem schur_data_of_normal_form [Infinite F] {d : ℕ} (hd : 2 ≤ d) (f : V → F)
    (hhom : ∀ (t : F) (X : V), f (t • X) = t ^ d * f X) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : V →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hdet : ∀ X : V, (A₀ + A₁ X).det = f X)
    (P Q : Matrix (Fin m) (Fin m) F) (i₀ : Fin m) (hP : P.det ≠ 0) (hQ : Q.det ≠ 0)
    (hPQ : P * A₀ * Q = diagonal (fun i => if i = i₀ then 0 else 1)) :
    ∃ S : SchurDataV f d {i : Fin m // ¬i = i₀},
      (∀ X j, S.b X j = (P.det * Q.det)⁻¹ * -(P * A₁ X * Q) i₀ j.1) ∧
      (∀ X i, S.c X i = (P * A₁ X * Q) i.1 i₀) ∧
      (∀ X i j, S.D X i j = -(P * A₁ X * Q) i.1 j.1) := by
  obtain ⟨N, rfl⟩ : ∃ N, d = N + 1 := ⟨d - 1, by omega⟩
  set κ := P.det * Q.det with hκ
  have hκne : κ ≠ 0 := mul_ne_zero hP hQ
  let ι := {i : Fin m // ¬i = i₀}
  let o := {i : Fin m // i = i₀}
  let e : o ⊕ ι ≃ Fin m := Equiv.sumCompl (fun i : Fin m => i = i₀)
  let Nf : V → Matrix (Fin m) (Fin m) F := fun X => P * A₁ X * Q
  have hNadd : ∀ X Y, Nf (X + Y) = Nf X + Nf Y := by
    intro X Y; simp [Nf, mul_add, add_mul]
  have hNsmul : ∀ (s : F) X, Nf (s • X) = s • Nf X := by
    intro s X; simp [Nf]
  let Am : V → Matrix o o F := fun X => Matrix.of fun i j => Nf X i.1 j.1
  let Bm : V → Matrix o ι F := fun X => Matrix.of fun i j => -Nf X i.1 j.1
  let Cm : V → Matrix ι o F := fun X => Matrix.of fun i j => Nf X i.1 j.1
  let Dm : V → Matrix ι ι F := fun X => Matrix.of fun i j => -Nf X i.1 j.1
  have hcore : ∀ X : V,
      (∀ k, k + 1 < N → (Bm X * Dm X ^ k * Cm X : Matrix o o F) default default = 0) ∧
      (1 ≤ N → (Bm X * Dm X ^ (N - 1) * Cm X : Matrix o o F) default default
        = κ * f X) := by
    intro X
    apply schur_core N (Am X) (Bm X) (Cm X) (Dm X) (κ * f X)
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
    rw [← hsub, det_submatrix_equiv_self, hfull, det_mul, det_mul, hdet, hhom]
    simp only [hκ]
    ring
  have hd : ((default : o) : Fin m) = i₀ := (default : o).2
  let b : V →ₗ[F] (ι → F) :=
    { toFun := fun X j => κ⁻¹ * -Nf X i₀ j.1
      map_add' := fun X Y => by funext j; simp [hNadd]; ring
      map_smul' := fun s X => by funext j; simp [hNsmul]; ring }
  let c : V →ₗ[F] (ι → F) :=
    { toFun := fun X i => Nf X i.1 i₀
      map_add' := fun X Y => by funext j; simp [hNadd]
      map_smul' := fun s X => by funext j; simp [hNsmul] }
  let D : V →ₗ[F] Matrix ι ι F :=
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
  refine ⟨{ b := b, c := c, D := D, hlow := ?_, htop := ?_ }, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ => rfl⟩
  · intro k hk X
    rw [hbc, (hcore X).1 k (by omega), mul_zero]
  · intro X
    rw [hbc, show N + 1 - 2 = N - 1 by omega, (hcore X).2 (by omega),
      inv_mul_cancel_left₀ hκne]


theorem card_compl_singleton {m : ℕ} (i₀ : Fin m) :
    Fintype.card {i : Fin m // ¬i = i₀} + 1 = m := by
  have h1 := Fintype.card_subtype_compl (fun i : Fin m => i = i₀)
  simp only [Fintype.card_subtype_eq, Fintype.card_fin] at h1
  have := i₀.isLt
  omega

/-- **Schur normal form for homogeneous functions.** -/
theorem schur_normal_form_hom [Infinite F] {d : ℕ} (hd : 2 ≤ d) (f : V → F)
    (hhom : ∀ (t : F) (X : V), f (t • X) = t ^ d * f X) {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) F) (A₁ : V →ₗ[F] Matrix (Fin m) (Fin m) F)
    (hdet : ∀ X : V, (A₀ + A₁ X).det = f X) (hreg : A₀.rank + 1 = m) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι),
      Fintype.card ι + 1 = m ∧ Nonempty (SchurDataV f d ι) := by
  obtain ⟨P, Q, i₀, hP, hQ, hPQ⟩ := exists_normal_form A₀ hreg
  obtain ⟨S, -⟩ := schur_data_of_normal_form hd f hhom A₀ A₁ hdet P Q i₀ hP hQ hPQ
  exact ⟨_, inferInstance, inferInstance, card_compl_singleton i₀, ⟨S⟩⟩

end PermN
