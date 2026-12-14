/-
Lemma 6, explicit witnesses: values of finite differences of the permanent at
0/1 matrices in standard position (kernel-checked over `ℤ`), and their transport
to general position and to an arbitrary field.
-/
import Perm5.Combinatorics

open Matrix Finset

namespace Perm5

/-- Indicator matrix of a pattern. -/
def Ind (R : Type*) [CommRing R] (P : Cell → Prop) [DecidablePred P] : M5 R :=
  Matrix.of fun i j => if P (i, j) then 1 else 0

theorem Ind_map {F : Type*} [CommRing F] (P : Cell → Prop) [DecidablePred P] :
    (Ind ℤ P).map (Int.cast : ℤ → F) = Ind F P := by
  ext i j
  by_cases h : P (i, j) <;> simp [Ind, h]

/-! ### Kernel computations over `ℤ` -/

/-- Row cells for the rank-4 witness. -/
def Pc4 : Fin 4 → Cell := ![(3, 3), (4, 4), (3, 4), (4, 3)]
/-- Column cells for the rank-4 witness. -/
def Qc4 : Fin 4 → Cell := ![(4, 4), (3, 3), (4, 3), (3, 4)]

/-- Row cells for the rank-6 witness (three full rows). -/
def PcR : Fin 3 ⊕ Fin 3 → Cell :=
  Sum.elim (fun a => (3, Fin.castLE (by norm_num) a)) (fun a => (4, Fin.castLE (by norm_num) a))
/-- Column cells for the rank-6 witness (three full rows). -/
def QcR : Fin 3 ⊕ Fin 3 → Cell :=
  Sum.elim (fun a => (4, Fin.castLE (by norm_num) a)) (fun a => (3, Fin.castLE (by norm_num) a))
/-- Row cells for the rank-6 witness (three full columns). -/
def PcC : Fin 3 ⊕ Fin 3 → Cell := fun i => ((PcR i).2, (PcR i).1)
/-- Column cells for the rank-6 witness (three full columns). -/
def QcC : Fin 3 ⊕ Fin 3 → Cell := fun i => ((QcR i).2, (QcR i).1)

/-- Gram matrix of the rank-4 witness: the identity. -/
def g4 : Fin 4 → Fin 4 → ℤ := fun i j => if i = j then 1 else 0

/-- Gram matrix of the rank-6 witness: two diagonal blocks `4 (J - I)`. -/
def g6 : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 → ℤ
  | Sum.inl a, Sum.inl b => if a = b then 0 else 4
  | Sum.inr a, Sum.inr b => if a = b then 0 else 4
  | _, _ => 0

theorem w4 : Δ (4, 4) permanent (Ind ℤ P4) = 1 := by
  simp only [Δ, permanent_eq_permRec]
  decide

theorem w2 : Δ (2, 2) (Δ (3, 3) (Δ (4, 4) permanent)) (Ind ℤ P2) = 1 := by
  simp only [Δ, permanent_eq_permRec]
  decide

theorem w3 : ∀ i j : Fin 4,
    Δ (Pc4 i) (Δ (Qc4 j) permanent) (Ind ℤ P3) = g4 i j := by
  simp only [Δ, permanent_eq_permRec]
  decide

theorem wR : ∀ i j : Fin 3 ⊕ Fin 3,
    Δ (PcR i) (Δ (QcR j) permanent) (Ind ℤ PR) = g6 i j := by
  simp only [Δ, permanent_eq_permRec]
  decide

theorem wC : ∀ i j : Fin 3 ⊕ Fin 3,
    Δ (PcC i) (Δ (QcC j) permanent) (Ind ℤ PC) = g6 i j := by
  simp only [Δ, permanent_eq_permRec]
  decide

/-! ### Transport -/

section Field

variable {F : Type*} [CommRing F]

theorem det_g4 [Nontrivial F] :
    (Matrix.of fun i j => ((g4 i j : ℤ) : F)).det ≠ 0 := by
  have : (Matrix.of fun i j => ((g4 i j : ℤ) : F)) = 1 := by
    ext i j
    by_cases h : i = j
    · subst h; simp [g4]
    · simp [g4, h]
  rw [this, det_one]
  exact one_ne_zero

theorem det_g6 (h2 : (2 : F) ≠ 0) [NoZeroDivisors F] :
    (Matrix.of fun i j => ((g6 i j : ℤ) : F)).det ≠ 0 := by
  set B : Matrix (Fin 3) (Fin 3) F := Matrix.of fun a b => if a = b then 0 else 4 with hBdef
  have hB : B.det = 2 ^ 7 := by
    rw [det_fin_three]
    simp [hBdef]
    norm_num
  have : (Matrix.of fun i j => ((g6 i j : ℤ) : F)) = fromBlocks B 0 0 B := by
    ext (a | a) (b | b)
    · by_cases h : a = b <;> simp [g6, hBdef, h]
    · simp [g6]
    · simp [g6]
    · by_cases h : a = b <;> simp [g6, hBdef, h]
  rw [this, det_fromBlocks_zero₁₂, hB]
  exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h2)

variable (ρ γ : Equiv.Perm (Fin 5))

/-- The witness matrix in general position. -/
def z0 (P : Cell → Prop) [DecidablePred P] : M5 F :=
  ∑ p ∈ Finset.univ.filter P, E (ρ p.1, γ p.2)

theorem z0_submatrix (P : Cell → Prop) [DecidablePred P] :
    (z0 ρ γ P : M5 F).submatrix ρ γ = (Ind ℤ P).map (Int.cast : ℤ → F) := by
  rw [Ind_map]
  ext i j
  have hiff : ∀ p : Cell, (p.1 = i ∧ p.2 = j) ↔ p = (i, j) := fun p =>
    ⟨fun h => Prod.ext h.1 h.2, fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩
  simp only [z0, submatrix_apply, Matrix.sum_apply, E_apply, EmbeddingLike.apply_eq_iff_eq, hiff,
    Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and, Ind, Matrix.of_apply]

theorem z0_span (P : Cell → Prop) [DecidablePred P] (S : Finset Cell)
    (hS : ∀ p, P p → (ρ p.1, γ p.2) ∈ S) :
    ∃ c : Cell → F, (z0 ρ γ P : M5 F) = ∑ q ∈ S, c q • E q := by
  classical
  set T : Finset Cell := (Finset.univ.filter P).image (fun p => (ρ p.1, γ p.2)) with hT
  have hTS : T ⊆ S := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact hS p (Finset.mem_filter.mp hp).2
  have hinj : Function.Injective (fun p : Cell => (ρ p.1, γ p.2)) := by
    intro p q h
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    exact Prod.ext h.1 h.2
  refine ⟨fun q => if q ∈ T then 1 else 0, ?_⟩
  have h1 : ∑ q ∈ S, (if q ∈ T then (1 : F) else 0) • (E q : M5 F)
      = ∑ q ∈ S, if q ∈ T then (E q : M5 F) else 0 := by
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> simp
  rw [h1, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hTS, hT,
    Finset.sum_image (fun p _ q _ h => hinj h)]
  rfl

theorem sub1 (p : Cell) (z : M5 F) :
    Δ p permanent (z.submatrix ρ γ) = Δ (ρ p.1, γ p.2) permanent z :=
  Δ_submatrix ρ γ (permanent_submatrix ρ γ) p z

theorem sub2 (p q : Cell) (z : M5 F) :
    Δ p (Δ q permanent) (z.submatrix ρ γ)
      = Δ (ρ p.1, γ p.2) (Δ (ρ q.1, γ q.2) permanent) z :=
  Δ_submatrix ρ γ (sub1 ρ γ q) p z

theorem sub3 (p q r : Cell) (z : M5 F) :
    Δ p (Δ q (Δ r permanent)) (z.submatrix ρ γ)
      = Δ (ρ p.1, γ p.2) (Δ (ρ q.1, γ q.2) (Δ (ρ r.1, γ r.2) permanent)) z :=
  Δ_submatrix ρ γ (sub2 ρ γ q r) p z

/-- General-position 4-matching witness. -/
theorem witness4 :
    Δ (ρ 4, γ 4) permanent (z0 ρ γ P4 : M5 F) = 1 := by
  have h := sub1 ρ γ (4, 4) (z0 ρ γ P4 : M5 F)
  rw [z0_submatrix, (isCast_permanent.diff (4, 4)) (Ind ℤ P4), w4] at h
  simpa using h.symm

/-- General-position 2-matching witness. -/
theorem witness2 :
    Δ (ρ 2, γ 2) (Δ (ρ 3, γ 3) (Δ (ρ 4, γ 4) permanent)) (z0 ρ γ P2 : M5 F) = 1 := by
  have h := sub3 ρ γ (2, 2) (3, 3) (4, 4) (z0 ρ γ P2 : M5 F)
  rw [z0_submatrix, (((isCast_permanent.diff (4, 4)).diff (3, 3)).diff (2, 2)) (Ind ℤ P2), w2] at h
  simpa using h.symm

/-- General-position Hessian witness: transports an integer Gram matrix. -/
theorem witnessG {κ : Type*} (P : Cell → Prop) [DecidablePred P] (Pc Qc : κ → Cell)
    (Gz : κ → κ → ℤ) (hG : ∀ i j, Δ (Pc i) (Δ (Qc j) permanent) (Ind ℤ P) = Gz i j)
    (i j : κ) :
    Δ (ρ (Pc i).1, γ (Pc i).2) (Δ (ρ (Qc j).1, γ (Qc j).2) permanent) (z0 ρ γ P : M5 F)
      = ((Gz i j : ℤ) : F) := by
  have h := sub2 ρ γ (Pc i) (Qc j) (z0 ρ γ P : M5 F)
  rw [z0_submatrix, ((isCast_permanent.diff (Qc j)).diff (Pc i)) (Ind ℤ P), hG] at h
  exact h.symm

end Field

end Perm5
