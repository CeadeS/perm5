/-
Exact values of the determinantal complexities of the small Pfaffians.

* `pf_4`: `dc = 4` and `sdc = 7` (`dc_pf4`, `sdc_pf4`).  The lower bounds come from the Schur
  normal form with `d = 2`: `pf_4 = b ⬝ c` (resp. `b ⬝ M b`), and the polar form of `pf_4` is
  nondegenerate, so `ker b ⊓ ker c = 0` (resp. `ker b = 0`).
* `pf_6`: `sdc = 21` (`sdc_pf6`).  With `y` the ten edges avoiding the vertex `0`,
  `pf_6 = yᵀ C(z) y` for a symmetric matrix `C(z)` linear in the edges `z` at the vertex `0`,
  and `det [[0, 0, yᵀ], [0, C, 1], [y, 1, 0]] = yᵀ C y`.  The lower bound is `sdc_pf6_ge`.
* `pf_6`: `11 ≤ dc ≤ 12` (`dc_pf6_bounds`), from a layered branching program with `5 + 6`
  inner vertices (`det [[0, u, 0], [0, 1, L], [w, 0, 1]] = uᵀ L w`).

The Pfaffians are expanded explicitly with `pfOn_vertex`, the expansion at a vertex.
-/
import Pfaffian.Small
import PermN.SymmUpper

open Finset Matrix

noncomputable section

namespace Pfaffian

open Hafnian

section ring

variable {S : Type*} [CommRing S] {m : ℕ}

/-- **Expansion at a vertex.** -/
theorem pfOn_vertex (R : Finset (Fin m)) (v : Fin m) (hv : v ∈ R) (x : Edge m → S) :
    pfOn R x = ∑ e ∈ univ.filter (fun e : Edge m => v ∈ ends e ∧ ends e ⊆ R),
      ((-1) ^ between (R \ ends e) e : S) * x e * pfOn (R \ ends e) x := by
  classical
  set T := univ.filter (fun e : Edge m => v ∈ ends e ∧ ends e ⊆ R) with hT
  have key : ∀ T' : Finset (Edge m), T' ⊆ T → pfOn R x
      = pfOn R (fun e => if e ∈ T' then 0 else x e)
        + ∑ e ∈ T', ((-1) ^ between (R \ ends e) e : S) * x e * pfOn (R \ ends e) x := by
    intro T'
    induction T' using Finset.induction_on with
    | empty => intro _; simp
    | insert e₀ T'' he₀ ih =>
      intro hsub
      have h0 := (Finset.mem_filter.mp (hsub (Finset.mem_insert_self _ _))).2
      rw [ih ((Finset.subset_insert _ _).trans hsub), Finset.sum_insert he₀,
        pfOn_expand R e₀ h0.2 (fun e => if e ∈ T'' then 0 else x e)]
      have hupd : Function.update (fun e => if e ∈ T'' then (0 : S) else x e) e₀ 0
          = fun e => if e ∈ insert e₀ T'' then 0 else x e := by
        funext e
        by_cases he : e = e₀
        · subst he; simp
        · simp [he]
      have hsubpf : pfOn (R \ ends e₀) (fun e => if e ∈ T'' then (0 : S) else x e)
          = pfOn (R \ ends e₀) x := by
        refine pfOn_congr _ fun e he => ?_
        split_ifs with heT
        · exfalso
          have hve := (Finset.mem_filter.mp (hsub (Finset.mem_insert_of_mem heT))).2.1
          exact (Finset.mem_sdiff.mp (he hve)).2 h0.1
        · rfl
      rw [hupd, hsubpf]
      simp only [he₀, ↓reduceIte]
      ring
  rw [key T subset_rfl, add_eq_right]
  refine Finset.sum_eq_zero fun A hA => ?_
  obtain ⟨e, ⟨heA, hve⟩, -⟩ := (mem_PMs.mp hA).2 v hv
  have heT : e ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve, (mem_PMs.mp hA).1 e heA⟩
  rw [Finset.prod_eq_zero heA (by simp [heT]), mul_zero]

theorem pfOn_vertex_of (R : Finset (Fin m)) (v : Fin m) (hv : v ∈ R) (L : Finset (Edge m))
    (hL : univ.filter (fun e : Edge m => v ∈ ends e ∧ ends e ⊆ R) = L) (x : Edge m → S) :
    pfOn R x = ∑ e ∈ L, ((-1) ^ between (R \ ends e) e : S) * x e * pfOn (R \ ends e) x := by
  rw [pfOn_vertex R v hv, hL]

end ring

/-- The edge `(i, j)`. -/
abbrev E {m : ℕ} (i j : Fin m) (h : i < j := by decide) : Edge m := ⟨(i, j), h⟩

theorem pfOn_pair {S : Type*} [CommRing S] {m : ℕ} (a b : Fin m) (h : a < b) (x : Edge m → S) :
    pfOn {a, b} x = x ⟨(a, b), h⟩ := by
  rw [pfOn_vertex_of {a, b} a (by simp) {⟨(a, b), h⟩} ?_]
  · have : ({a, b} : Finset (Fin m)) \ ends ⟨(a, b), h⟩ = ∅ := by simp [ends]
    simp [this, pfOn_empty, between]
  · ext ⟨⟨p, q⟩, hpq⟩
    simp only [ends, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Finset.insert_subset_iff, Finset.singleton_subset_iff,
      Subtype.mk.injEq, Prod.mk.injEq]
    have hpq' : p < q := hpq
    rw [Fin.lt_def] at h hpq'
    simp only [Fin.ext_iff]
    omega

theorem pf4_eq {S : Type*} [CommRing S] (x : Edge 4 → S) :
    pfOn univ x = x (E 0 1) * x (E 2 3) - x (E 0 2) * x (E 1 3) + x (E 0 3) * x (E 1 2) := by
  rw [pfOn_vertex_of univ 0 (mem_univ _) {E 0 1, E 0 2, E 0 3} (by decide)]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [show univ \ ends (E 0 1 : Edge 4) = {2, 3} by decide,
    show univ \ ends (E 0 2 : Edge 4) = {1, 3} by decide,
    show univ \ ends (E 0 3 : Edge 4) = {1, 2} by decide]
  rw [pfOn_pair _ _ (by decide), pfOn_pair _ _ (by decide), pfOn_pair _ _ (by decide)]
  rw [show between ({2, 3} : Finset (Fin 4)) (E 0 1) = 0 by decide,
    show between ({1, 3} : Finset (Fin 4)) (E 0 2) = 1 by decide,
    show between ({1, 2} : Finset (Fin 4)) (E 0 3) = 2 by decide]
  ring

theorem pf6_eq {S : Type*} [CommRing S] (x : Edge 6 → S) :
    pfOn univ x = x (E 0 1) * x (E 2 3) * x (E 4 5) - x (E 0 1) * x (E 2 4) * x (E 3 5) + x (E 0 1) * x (E 2 5) * x (E 3 4) - x (E 0 2) * x (E 1 3) * x (E 4 5) + x (E 0 2) * x (E 1 4) * x (E 3 5) - x (E 0 2) * x (E 1 5) * x (E 3 4) + x (E 0 3) * x (E 1 2) * x (E 4 5) - x (E 0 3) * x (E 1 4) * x (E 2 5) + x (E 0 3) * x (E 1 5) * x (E 2 4) - x (E 0 4) * x (E 1 2) * x (E 3 5) + x (E 0 4) * x (E 1 3) * x (E 2 5) - x (E 0 4) * x (E 1 5) * x (E 2 3) + x (E 0 5) * x (E 1 2) * x (E 3 4) - x (E 0 5) * x (E 1 3) * x (E 2 4) + x (E 0 5) * x (E 1 4) * x (E 2 3) := by
  rw [pfOn_vertex_of univ 0 (mem_univ _) {E 0 1, E 0 2, E 0 3, E 0 4, E 0 5} (by decide)]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [show univ \ ends (E 0 1 : Edge 6) = {2, 3, 4, 5} by decide]
  rw [show univ \ ends (E 0 2 : Edge 6) = {1, 3, 4, 5} by decide]
  rw [show univ \ ends (E 0 3 : Edge 6) = {1, 2, 4, 5} by decide]
  rw [show univ \ ends (E 0 4 : Edge 6) = {1, 2, 3, 5} by decide]
  rw [show univ \ ends (E 0 5 : Edge 6) = {1, 2, 3, 4} by decide]
  rw [show between ({2, 3, 4, 5} : Finset (Fin 6)) (E 0 1) = 0 by decide]
  rw [pfOn_vertex_of ({2, 3, 4, 5} : Finset (Fin 6)) 2 (by decide) {E 2 3, E 2 4, E 2 5} (by decide)]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [show ({2, 3, 4, 5} : Finset (Fin 6)) \ ends (E 2 3) = {4, 5} by decide,
    show between ({4, 5} : Finset (Fin 6)) (E 2 3) = 0 by decide]
  rw [show ({2, 3, 4, 5} : Finset (Fin 6)) \ ends (E 2 4) = {3, 5} by decide,
    show between ({3, 5} : Finset (Fin 6)) (E 2 4) = 1 by decide]
  rw [show ({2, 3, 4, 5} : Finset (Fin 6)) \ ends (E 2 5) = {3, 4} by decide,
    show between ({3, 4} : Finset (Fin 6)) (E 2 5) = 2 by decide]
  rw [show between ({1, 3, 4, 5} : Finset (Fin 6)) (E 0 2) = 1 by decide]
  rw [pfOn_vertex_of ({1, 3, 4, 5} : Finset (Fin 6)) 1 (by decide) {E 1 3, E 1 4, E 1 5} (by decide)]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [show ({1, 3, 4, 5} : Finset (Fin 6)) \ ends (E 1 3) = {4, 5} by decide,
    show between ({4, 5} : Finset (Fin 6)) (E 1 3) = 0 by decide]
  rw [show ({1, 3, 4, 5} : Finset (Fin 6)) \ ends (E 1 4) = {3, 5} by decide,
    show between ({3, 5} : Finset (Fin 6)) (E 1 4) = 1 by decide]
  rw [show ({1, 3, 4, 5} : Finset (Fin 6)) \ ends (E 1 5) = {3, 4} by decide,
    show between ({3, 4} : Finset (Fin 6)) (E 1 5) = 2 by decide]
  rw [show between ({1, 2, 4, 5} : Finset (Fin 6)) (E 0 3) = 2 by decide]
  rw [pfOn_vertex_of ({1, 2, 4, 5} : Finset (Fin 6)) 1 (by decide) {E 1 2, E 1 4, E 1 5} (by decide)]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [show ({1, 2, 4, 5} : Finset (Fin 6)) \ ends (E 1 2) = {4, 5} by decide,
    show between ({4, 5} : Finset (Fin 6)) (E 1 2) = 0 by decide]
  rw [show ({1, 2, 4, 5} : Finset (Fin 6)) \ ends (E 1 4) = {2, 5} by decide,
    show between ({2, 5} : Finset (Fin 6)) (E 1 4) = 1 by decide]
  rw [show ({1, 2, 4, 5} : Finset (Fin 6)) \ ends (E 1 5) = {2, 4} by decide,
    show between ({2, 4} : Finset (Fin 6)) (E 1 5) = 2 by decide]
  rw [show between ({1, 2, 3, 5} : Finset (Fin 6)) (E 0 4) = 3 by decide]
  rw [pfOn_vertex_of ({1, 2, 3, 5} : Finset (Fin 6)) 1 (by decide) {E 1 2, E 1 3, E 1 5} (by decide)]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [show ({1, 2, 3, 5} : Finset (Fin 6)) \ ends (E 1 2) = {3, 5} by decide,
    show between ({3, 5} : Finset (Fin 6)) (E 1 2) = 0 by decide]
  rw [show ({1, 2, 3, 5} : Finset (Fin 6)) \ ends (E 1 3) = {2, 5} by decide,
    show between ({2, 5} : Finset (Fin 6)) (E 1 3) = 1 by decide]
  rw [show ({1, 2, 3, 5} : Finset (Fin 6)) \ ends (E 1 5) = {2, 3} by decide,
    show between ({2, 3} : Finset (Fin 6)) (E 1 5) = 2 by decide]
  rw [show between ({1, 2, 3, 4} : Finset (Fin 6)) (E 0 5) = 4 by decide]
  rw [pfOn_vertex_of ({1, 2, 3, 4} : Finset (Fin 6)) 1 (by decide) {E 1 2, E 1 3, E 1 4} (by decide)]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [show ({1, 2, 3, 4} : Finset (Fin 6)) \ ends (E 1 2) = {3, 4} by decide,
    show between ({3, 4} : Finset (Fin 6)) (E 1 2) = 0 by decide]
  rw [show ({1, 2, 3, 4} : Finset (Fin 6)) \ ends (E 1 3) = {2, 4} by decide,
    show between ({2, 4} : Finset (Fin 6)) (E 1 3) = 1 by decide]
  rw [show ({1, 2, 3, 4} : Finset (Fin 6)) \ ends (E 1 4) = {2, 3} by decide,
    show between ({2, 3} : Finset (Fin 6)) (E 1 4) = 2 by decide]
  rw [pfOn_pair _ _ (by decide)]
  rw [pfOn_pair _ _ (by decide)]
  rw [pfOn_pair _ _ (by decide)]
  rw [pfOn_pair _ _ (by decide)]
  rw [pfOn_pair _ _ (by decide)]
  rw [pfOn_pair _ _ (by decide)]
  ring

/-! ### Two block determinants -/

section Blocks

variable {F : Type*} [Field F]

/-- `det [[0, 0, yᵀ], [0, C, 1], [y, 1, 0]] = (-1) ^ |ι| * yᵀ C y`. -/
theorem det_symBlock {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι F) (y : ι → F) :
    (fromBlocks (0 : Matrix Unit Unit F) (fromCols 0 (Matrix.of fun _ k => y k))
      (fromRows 0 (Matrix.of fun k _ => y k)) (fromBlocks C 1 1 0)).det
      = (-1) ^ Fintype.card ι * (y ⬝ᵥ (C *ᵥ y)) := by
  set D : Matrix (ι ⊕ ι) (ι ⊕ ι) F := fromBlocks C 1 1 0 with hD
  have hDD : D * fromBlocks 0 1 1 (-C) = 1 := by
    rw [hD, fromBlocks_multiply]
    simp [← fromBlocks_one]
  let _ : Invertible D := invertibleOfRightInverse D _ hDD
  have hdetD : D.det = (-1) ^ Fintype.card ι := by
    have e : D = fromBlocks 1 C 0 1 * PermN.antiBlock (1 : Matrix ι ι F) := by
      rw [hD, PermN.antiBlock, fromBlocks_multiply]
      simp
    rw [e, det_mul, det_fromBlocks_zero₂₁, PermN.det_antiBlock _ det_one]
    simp
  rw [det_fromBlocks₂₂, hdetD, det_unique]
  congr 1
  rw [show ⅟D = fromBlocks 0 1 1 (-C) from rfl]
  simp [Matrix.mul_apply, fromBlocks, dotProduct, mulVec,
    Finset.mul_sum, Finset.sum_neg_distrib, fromRows_apply_inl, fromRows_apply_inr,
    fromCols_apply_inl, fromCols_apply_inr]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- `det [[0, u, 0], [0, 1, L], [w, 0, 1]] = uᵀ L w`. -/
theorem det_abpBlock {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (u : α → F) (L : Matrix α β F) (w : β → F) :
    (fromBlocks (0 : Matrix Unit Unit F) (fromCols (Matrix.of fun _ k => u k) 0)
      (fromRows 0 (Matrix.of fun k _ => w k)) (fromBlocks 1 L 0 1)).det
      = u ⬝ᵥ (L *ᵥ w) := by
  set N : Matrix (α ⊕ β) (α ⊕ β) F := fromBlocks 1 L 0 1 with hN
  have hNN : N * fromBlocks 1 (-L) 0 1 = 1 := by
    rw [hN, fromBlocks_multiply]
    simp [← fromBlocks_one]
  let _ : Invertible N := invertibleOfRightInverse N _ hNN
  have hdetN : N.det = 1 := by rw [hN, det_fromBlocks_zero₂₁]; simp
  rw [det_fromBlocks₂₂, hdetN, one_mul, det_unique]
  rw [show ⅟N = fromBlocks 1 (-L) 0 1 from rfl]
  simp [Matrix.mul_apply, fromBlocks, dotProduct, mulVec,
    Finset.mul_sum, Finset.sum_neg_distrib, fromRows_apply_inl, fromRows_apply_inr,
    fromCols_apply_inl, fromCols_apply_inr]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end Blocks

/-! ### `pf_6`: a symmetric representation of size `21` and one of size `12` -/

section Pf6

variable {F : Type*} [Field F]

/-- The ten edges that avoid the vertex `0`. -/
def yE : Fin 10 → Edge 6 := ![E 1 2, E 1 3, E 1 4, E 1 5, E 2 3, E 2 4, E 2 5, E 3 4, E 3 5, E 4 5]

/-- The five edges at the vertex `0`. -/
def uE : Fin 5 → Edge 6 := ![E 0 1, E 0 2, E 0 3, E 0 4, E 0 5]

/-- The six edges inside `{2, 3, 4, 5}`. -/
def wE : Fin 6 → Edge 6 := ![E 2 3, E 2 4, E 2 5, E 3 4, E 3 5, E 4 5]

def Cmat (g : F) (x : Edge 6 → F) : Matrix (Fin 10) (Fin 10) F :=
  !![0, 0, 0, 0, 0, 0, 0, g * x (E 0 5), -(g * x (E 0 4)), g * x (E 0 3);
    0, 0, 0, 0, 0, -(g * x (E 0 5)), g * x (E 0 4), 0, 0, -(g * x (E 0 2));
    0, 0, 0, 0, g * x (E 0 5), 0, -(g * x (E 0 3)), 0, g * x (E 0 2), 0;
    0, 0, 0, 0, -(g * x (E 0 4)), g * x (E 0 3), 0, -(g * x (E 0 2)), 0, 0;
    0, 0, g * x (E 0 5), -(g * x (E 0 4)), 0, 0, 0, 0, 0, g * x (E 0 1);
    0, -(g * x (E 0 5)), 0, g * x (E 0 3), 0, 0, 0, 0, -(g * x (E 0 1)), 0;
    0, g * x (E 0 4), -(g * x (E 0 3)), 0, 0, 0, 0, g * x (E 0 1), 0, 0;
    g * x (E 0 5), 0, 0, -(g * x (E 0 2)), 0, 0, g * x (E 0 1), 0, 0, 0;
    -(g * x (E 0 4)), 0, g * x (E 0 2), 0, 0, -(g * x (E 0 1)), 0, 0, 0, 0;
    g * x (E 0 3), -(g * x (E 0 2)), 0, 0, g * x (E 0 1), 0, 0, 0, 0, 0]

def Lmat (x : Edge 6 → F) : Matrix (Fin 5) (Fin 6) F :=
  !![0, 0, 0, x (E 2 5), -x (E 2 4), x (E 2 3);
    0, 0, 0, -x (E 1 5), x (E 1 4), -x (E 1 3);
    0, x (E 1 5), -x (E 1 4), 0, 0, x (E 1 2);
    -x (E 1 5), 0, x (E 1 3), 0, -x (E 1 2), 0;
    x (E 1 4), -x (E 1 3), 0, x (E 1 2), 0, 0]


theorem Cmat_symm (g : F) (x : Edge 6 → F) : (Cmat g x)ᵀ = Cmat g x := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [Cmat]

theorem Cmat_add (g : F) (x y : Edge 6 → F) : Cmat g (x + y) = Cmat g x + Cmat g y := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [Cmat] <;> ring

theorem Cmat_smul (g t : F) (x : Edge 6 → F) : Cmat g (t • x) = t • Cmat g x := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [Cmat] <;> ring

theorem Lmat_add (x y : Edge 6 → F) : Lmat (x + y) = Lmat x + Lmat y := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [Lmat] <;> ring

theorem Lmat_smul (t : F) (x : Edge 6 → F) : Lmat (t • x) = t • Lmat x := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [Lmat]

/-- **`pf_6 = yᵀ C(z) y`** (`2 g = 1`). -/
theorem quad_Cmat {g : F} (hg : 2 * g = 1) (x : Edge 6 → F) :
    (fun k => x (yE k)) ⬝ᵥ (Cmat g x *ᵥ fun k => x (yE k)) = pfOn univ x := by
  rw [pf6_eq]
  simp only [dotProduct, mulVec, Fin.sum_univ_succ, Fin.sum_univ_zero, Cmat, yE]
  simp
  linear_combination (x (E 0 1) * x (E 2 3) * x (E 4 5) - x (E 0 1) * x (E 2 4) * x (E 3 5) + x (E 0 1) * x (E 2 5) * x (E 3 4) - x (E 0 2) * x (E 1 3) * x (E 4 5) + x (E 0 2) * x (E 1 4) * x (E 3 5) - x (E 0 2) * x (E 1 5) * x (E 3 4) + x (E 0 3) * x (E 1 2) * x (E 4 5) - x (E 0 3) * x (E 1 4) * x (E 2 5) + x (E 0 3) * x (E 1 5) * x (E 2 4) - x (E 0 4) * x (E 1 2) * x (E 3 5) + x (E 0 4) * x (E 1 3) * x (E 2 5) - x (E 0 4) * x (E 1 5) * x (E 2 3) + x (E 0 5) * x (E 1 2) * x (E 3 4) - x (E 0 5) * x (E 1 3) * x (E 2 4) + x (E 0 5) * x (E 1 4) * x (E 2 3)) * hg

/-- **`pf_6 = uᵀ L w`** (a layered branching program with `5 + 6` inner vertices). -/
theorem tri_Lmat (x : Edge 6 → F) :
    (fun j => x (uE j)) ⬝ᵥ (Lmat x *ᵥ fun k => x (wE k))
      = pfOn univ x := by
  rw [pf6_eq]
  simp only [dotProduct, mulVec, Fin.sum_univ_succ, Fin.sum_univ_zero, Lmat, uE, wE]
  simp
  ring

/-- The linear part of the symmetric representation of size `21`. -/
def T21 (g : F) : (Edge 6 → F) →ₗ[F] Matrix (Unit ⊕ (Fin 10 ⊕ Fin 10)) (Unit ⊕ (Fin 10 ⊕ Fin 10)) F where
  toFun x := fromBlocks 0 (fromCols 0 (Matrix.of fun _ k => x (yE k)))
    (fromRows 0 (Matrix.of fun k _ => x (yE k))) (fromBlocks (Cmat g x) 0 0 0)
  map_add' x y := by
    rw [Cmat_add]
    ext (u | i | i) (u' | j | j) <;> simp
  map_smul' t x := by
    rw [Cmat_smul]
    ext (u | i | i) (u' | j | j) <;> simp

/-- The constant part of the symmetric representation of size `21`. -/
def A21 : Matrix (Unit ⊕ (Fin 10 ⊕ Fin 10)) (Unit ⊕ (Fin 10 ⊕ Fin 10)) F :=
  fromBlocks 0 0 0 (fromBlocks 0 1 1 0)

theorem A21_add (g : F) (x : Edge 6 → F) : A21 + T21 g x
    = fromBlocks 0 (fromCols 0 (Matrix.of fun _ k => x (yE k)))
      (fromRows 0 (Matrix.of fun k _ => x (yE k))) (fromBlocks (Cmat g x) 1 1 0) := by
  ext (u | i | i) (u' | j | j) <;> simp [A21, T21, Matrix.one_apply]

/-- **`sdc(pf_6) ≤ 21`**: an explicit symmetric representation of size `21` (`2 ≠ 0`). -/
theorem sdc_pf6_le (h2 : (2 : F) ≠ 0) :
    ∃ (A₀ : Matrix (Fin 21) (Fin 21) F) (A₁ : (Edge 6 → F) →ₗ[F] Matrix (Fin 21) (Fin 21) F),
      A₀ᵀ = A₀ ∧ (∀ x, (A₁ x)ᵀ = A₁ x) ∧ ∀ x, (A₀ + A₁ x).det = pfOn univ x := by
  let e : Unit ⊕ (Fin 10 ⊕ Fin 10) ≃ Fin 21 := Fintype.equivFinOfCardEq (by simp)
  have hg : 2 * (2⁻¹ : F) = 1 := mul_inv_cancel₀ h2
  refine ⟨reindex e e A21, (reindexLinearEquiv F F e e).toLinearMap.comp (T21 2⁻¹), ?_, ?_, ?_⟩
  · rw [transpose_reindex]
    congr 1
    ext (u | i | i) (u' | j | j) <;> simp [A21, Matrix.one_apply, eq_comm]
  · intro x
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      coe_reindexLinearEquiv, transpose_reindex]
    congr 1
    have hC := Cmat_symm (2⁻¹ : F) x
    ext (u | i | i) (u' | j | j) <;> simp [T21]
    exact (congrFun (congrFun hC j) i).symm
  · intro x
    have : reindex e e A21 + (reindexLinearEquiv F F e e).toLinearMap.comp (T21 2⁻¹) x
        = reindex e e (A21 + T21 2⁻¹ x) := by
      ext i j
      simp
    rw [this, det_reindex_self, A21_add, det_symBlock, quad_Cmat hg]
    norm_num

/-- The linear part of the representation of size `12`. -/
def T12 : (Edge 6 → F) →ₗ[F] Matrix (Unit ⊕ (Fin 5 ⊕ Fin 6)) (Unit ⊕ (Fin 5 ⊕ Fin 6)) F where
  toFun x := fromBlocks 0 (fromCols (Matrix.of fun _ j => x (uE j)) 0)
    (fromRows 0 (Matrix.of fun k _ => x (wE k))) (fromBlocks 0 (Lmat x) 0 0)
  map_add' x y := by
    rw [Lmat_add]
    ext (u | i | i) (u' | j | j) <;> simp
  map_smul' t x := by
    rw [Lmat_smul]
    ext (u | i | i) (u' | j | j) <;> simp

/-- The constant part of the representation of size `12`. -/
def A12 : Matrix (Unit ⊕ (Fin 5 ⊕ Fin 6)) (Unit ⊕ (Fin 5 ⊕ Fin 6)) F :=
  fromBlocks 0 0 0 (fromBlocks 1 0 0 1)

theorem A12_add (x : Edge 6 → F) : A12 + T12 x
    = fromBlocks 0 (fromCols (Matrix.of fun _ j => x (uE j)) 0)
      (fromRows 0 (Matrix.of fun k _ => x (wE k))) (fromBlocks 1 (Lmat x) 0 1) := by
  ext (u | i | i) (u' | j | j) <;> simp [A12, T12, Matrix.one_apply]

/-- **`dc(pf_6) ≤ 12`**: an explicit representation of size `12`, over every field. -/
theorem dc_pf6_le :
    ∃ (A₀ : Matrix (Fin 12) (Fin 12) F) (A₁ : (Edge 6 → F) →ₗ[F] Matrix (Fin 12) (Fin 12) F),
      ∀ x, (A₀ + A₁ x).det = pfOn univ x := by
  let e : Unit ⊕ (Fin 5 ⊕ Fin 6) ≃ Fin 12 := Fintype.equivFinOfCardEq (by simp)
  refine ⟨reindex e e A12, (reindexLinearEquiv F F e e).toLinearMap.comp T12, fun x => ?_⟩
  have : reindex e e A12 + (reindexLinearEquiv F F e e).toLinearMap.comp T12 x
      = reindex e e (A12 + T12 x) := by
    ext i j
    simp
  rw [this, det_reindex_self, A12_add, det_abpBlock, tri_Lmat]

end Pf6

/-! ### `pf_4`: `dc = 4` and `sdc = 7` -/

section Pf4

variable {F : Type*} [Field F]

/-- The polar form of `pf_4` is nondegenerate. -/
theorem pf4_nondeg (z : Edge 4 → F) (h : ∀ y, pfOn univ (z + y) = pfOn univ y) : z = 0 := by
  have h0 := h 0
  have key : ∀ f : Edge 4, pfOn univ (z + Pi.single f 1) = pfOn univ (Pi.single f (1 : F)) :=
    fun f => h _
  have k1 := key (E 0 1)
  have k2 := key (E 0 2)
  have k3 := key (E 0 3)
  have k4 := key (E 1 2)
  have k5 := key (E 1 3)
  have k6 := key (E 2 3)
  simp only [pf4_eq, Pi.add_apply, Pi.zero_apply, add_zero] at h0 k1 k2 k3 k4 k5 k6
  simp at k1 k2 k3 k4 k5 k6
  have f01 : z (E 0 1) = 0 := by linear_combination k6 - h0
  have f02 : z (E 0 2) = 0 := by linear_combination h0 - k5
  have f03 : z (E 0 3) = 0 := by linear_combination k4 - h0
  have f12 : z (E 1 2) = 0 := by linear_combination k3 - h0
  have f13 : z (E 1 3) = 0 := by linear_combination h0 - k2
  have f23 : z (E 2 3) = 0 := by linear_combination k1 - h0
  funext ⟨⟨a, b⟩, hab⟩
  fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
    first | exact f01 | exact f02 | exact f03 | exact f12 | exact f13 | exact f23
/-- A vector in the kernels of `b` and `c` with `b ⬝ c = pf_4` is zero. -/
theorem pf4_ker {ι : Type*} [Fintype ι] (b c : (Edge 4 → F) →ₗ[F] (ι → F))
    (htop : ∀ y, b y ⬝ᵥ c y = pfOn univ y) {z : Edge 4 → F} (hb : b z = 0) (hc : c z = 0) :
    z = 0 :=
  pf4_nondeg z fun y => by rw [← htop, ← htop, map_add, map_add, hb, hc, zero_add, zero_add]

theorem finrank_edge4 : Module.finrank F (Edge 4 → F) = 6 := by
  rw [Module.finrank_fintype_fun_eq_card]; decide

/-- The edges at the vertex `0` of `K_4`. -/
def uF : Fin 3 → Edge 4 := ![E 0 1, E 0 2, E 0 3]

/-- The matching column `(-x₂₃, x₁₃, -x₁₂)`. -/
def w4 (x : Edge 4 → F) : Fin 3 → F := ![-x (E 2 3), x (E 1 3), -x (E 1 2)]

/-- The linear part of the representation `[[0, u], [w, 1]]` of `pf_4`. -/
def T4 : (Edge 4 → F) →ₗ[F] Matrix (Unit ⊕ Fin 3) (Unit ⊕ Fin 3) F where
  toFun x := fromBlocks 0 (Matrix.of fun _ k => x (uF k)) (Matrix.of fun k _ => w4 x k) 0
  map_add' x y := by
    ext (u | i) (u' | j) <;> simp [w4]
    fin_cases i <;> simp <;> ring
  map_smul' t x := by
    ext (u | i) (u' | j) <;> simp [w4]
    fin_cases i <;> simp

theorem T4_sum (x : Edge 4 → F) :
    (fromBlocks 0 0 0 1 : Matrix (Unit ⊕ Fin 3) (Unit ⊕ Fin 3) F) + T4 x
      = fromBlocks 0 (Matrix.of fun _ k => x (uF k)) (Matrix.of fun k _ => w4 x k) 1 := by
  simp [T4, fromBlocks_add]

theorem det_T4 (x : Edge 4 → F) :
    (fromBlocks 0 (Matrix.of fun _ k => x (uF k)) (Matrix.of fun k _ => w4 x k) 1 :
      Matrix (Unit ⊕ Fin 3) (Unit ⊕ Fin 3) F).det = pfOn univ x := by
  rw [det_fromBlocks_one₂₂, det_unique, pf4_eq]
  simp [Matrix.mul_apply, Fin.sum_univ_succ, uF, w4]
  ring

/-- **`dc(pf_4) ≤ 4`.** -/
theorem dc_pf4_le :
    ∃ (A₀ : Matrix (Fin 4) (Fin 4) F) (A₁ : (Edge 4 → F) →ₗ[F] Matrix (Fin 4) (Fin 4) F),
      ∀ x, (A₀ + A₁ x).det = pfOn univ x := by
  let e : Unit ⊕ Fin 3 ≃ Fin 4 := Fintype.equivFinOfCardEq (by simp)
  refine ⟨reindex e e (fromBlocks 0 0 0 1), (reindexLinearEquiv F F e e).toLinearMap.comp T4,
    fun x => ?_⟩
  have : reindex e e (fromBlocks 0 0 0 1) + (reindexLinearEquiv F F e e).toLinearMap.comp T4 x
      = reindex e e ((fromBlocks 0 0 0 1 : Matrix (Unit ⊕ Fin 3) (Unit ⊕ Fin 3) F) + T4 x) := by
    ext i j
    simp
  rw [this, det_reindex_self, T4_sum, det_T4]

/-- **`sdc(pf_4) ≤ 7`** (`2 ≠ 0`). -/
theorem sdc_pf4_le (h2 : (2 : F) ≠ 0) :
    ∃ (A₀ : Matrix (Fin 7) (Fin 7) F) (A₁ : (Edge 4 → F) →ₗ[F] Matrix (Fin 7) (Fin 7) F),
      A₀ᵀ = A₀ ∧ (∀ x, (A₁ x)ᵀ = A₁ x) ∧ ∀ x, (A₀ + A₁ x).det = pfOn univ x := by
  have hN : ∀ x, ((fromBlocks 0 0 0 1 : Matrix (Unit ⊕ Fin 3) (Unit ⊕ Fin 3) F)
      + T4 x).toBlocks₂₂.det = 1 := fun x => by rw [T4_sum, toBlocks_fromBlocks₂₂, det_one]
  have hD : ∀ x, (-1) ^ Fintype.card (Fin 3) * (2 * -2⁻¹)
      * ((fromBlocks 0 0 0 1 : Matrix (Unit ⊕ Fin 3) (Unit ⊕ Fin 3) F) + T4 x).det
        = pfOn univ x := fun x => by
    rw [T4_sum, det_T4, Fintype.card_fin, mul_neg, mul_inv_cancel₀ h2]
    ring
  have h00 : pfOn univ (0 : Edge 4 → F) = 0 := by rw [pf4_eq]; simp
  obtain ⟨A₀, A₁, h0, h1, hd, -⟩ := PermN.exists_symm_of_block (F := F) (ι := Fin 3) (n := 7)
    (by simp) (-2⁻¹) (fromBlocks 0 0 0 1) T4 (pfOn univ) hN hD h00
  exact ⟨A₀, A₁, h0, h1, hd⟩

variable [Infinite F]

/-- **`dc(pf_4) ≥ 4`.** -/
theorem dc_pf4_ge {k : ℕ} (A₀ : Matrix (Fin k) (Fin k) F)
    (A₁ : (Edge (2 * 2) → F) →ₗ[F] Matrix (Fin k) (Fin k) F)
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) : 4 ≤ k := by
  obtain ⟨ι, _, _, hcard, ⟨S⟩⟩ :=
    PermN.schur_normal_form_hom (V := Edge (2 * 2) → F) (d := 2) le_rfl
      (pfOn univ : (Edge (2 * 2) → F) → F) (pf_smul 2) A₀ A₁ hdet
      (regular_of_rep le_rfl A₀ A₁ hdet)
  have htop : ∀ y, S.b y ⬝ᵥ S.c y = pfOn univ y := fun y => by simpa using S.htop y
  by_contra hk
  let Φ := S.b.prod S.c
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  have hle := Submodule.finrank_le (LinearMap.range Φ)
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card] at hle
  rw [finrank_edge4] at hrn
  obtain ⟨⟨z, hz⟩, hz0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank F (LinearMap.ker Φ) by omega)
  have hz' : S.b z = 0 ∧ S.c z = 0 := by
    simpa [Φ, LinearMap.mem_ker, Prod.ext_iff] using hz
  exact hz0 (Subtype.ext (pf4_ker S.b S.c htop hz'.1 hz'.2))

/-- **`sdc(pf_4) ≥ 7`** (`2 ≠ 0`). -/
theorem sdc_pf4_ge (h2 : (2 : F) ≠ 0) {k : ℕ} (A₀ : Matrix (Fin k) (Fin k) F)
    (A₁ : (Edge (2 * 2) → F) →ₗ[F] Matrix (Fin k) (Fin k) F)
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ x, (A₁ x)ᵀ = A₁ x)
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) : 7 ≤ k := by
  obtain ⟨ι, _, _, hcard, S, M, -, -, hcM, -⟩ :=
    PermN.symm_schur_normal_form (V := Edge (2 * 2) → F) (d := 2) h2 le_rfl
      (pfOn univ : (Edge (2 * 2) → F) → F) (pf_smul 2) A₀ A₁ hsym₀ hsym₁ hdet
      (regular_of_symm_rep h2 le_rfl A₀ A₁ hsym₀ hsym₁ hdet)
  have htop : ∀ y, S.b y ⬝ᵥ S.c y = pfOn univ y := fun y => by simpa using S.htop y
  by_contra hk
  have hrn := LinearMap.finrank_range_add_finrank_ker S.b
  have hle := Submodule.finrank_le (LinearMap.range S.b)
  rw [Module.finrank_fintype_fun_eq_card] at hle
  rw [finrank_edge4] at hrn
  obtain ⟨⟨z, hz⟩, hz0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank F (LinearMap.ker S.b) by omega)
  have hb : S.b z = 0 := hz
  have hc : S.c z = 0 := by rw [hcM, hb, mulVec_zero]
  exact hz0 (Subtype.ext (pf4_ker S.b S.c htop hb hc))

/-- **`dc(pf_4) = 4`.** -/
theorem dc_pf4 :
    (∃ (A₀ : Matrix (Fin 4) (Fin 4) F) (A₁ : (Edge (2 * 2) → F) →ₗ[F] Matrix (Fin 4) (Fin 4) F),
      ∀ x, (A₀ + A₁ x).det = pfOn univ x) ∧
    ∀ {k : ℕ} (A₀ : Matrix (Fin k) (Fin k) F)
      (A₁ : (Edge (2 * 2) → F) →ₗ[F] Matrix (Fin k) (Fin k) F),
      (∀ x, (A₀ + A₁ x).det = pfOn univ x) → 4 ≤ k :=
  ⟨dc_pf4_le, fun A₀ A₁ hdet => dc_pf4_ge A₀ A₁ hdet⟩

/-- **`sdc(pf_4) = 7`** (`2 ≠ 0`). -/
theorem sdc_pf4 (h2 : (2 : F) ≠ 0) :
    (∃ (A₀ : Matrix (Fin 7) (Fin 7) F) (A₁ : (Edge (2 * 2) → F) →ₗ[F] Matrix (Fin 7) (Fin 7) F),
      A₀ᵀ = A₀ ∧ (∀ x, (A₁ x)ᵀ = A₁ x) ∧ ∀ x, (A₀ + A₁ x).det = pfOn univ x) ∧
    ∀ {k : ℕ} (A₀ : Matrix (Fin k) (Fin k) F)
      (A₁ : (Edge (2 * 2) → F) →ₗ[F] Matrix (Fin k) (Fin k) F),
      A₀ᵀ = A₀ → (∀ x, (A₁ x)ᵀ = A₁ x) → (∀ x, (A₀ + A₁ x).det = pfOn univ x) → 7 ≤ k :=
  ⟨sdc_pf4_le h2, fun A₀ A₁ hs₀ hs₁ hdet => sdc_pf4_ge h2 A₀ A₁ hs₀ hs₁ hdet⟩

end Pf4

/-! ### `pf_6`: `sdc = 21` and `11 ≤ dc ≤ 12` -/

section Pf6Exact

variable {F : Type*} [Field F] [Infinite F]

/-- **`sdc(pf_6) = 21`** (`2 ≠ 0`). -/
theorem sdc_pf6 (h2 : (2 : F) ≠ 0) :
    (∃ (A₀ : Matrix (Fin 21) (Fin 21) F)
      (A₁ : (Edge (2 * 3) → F) →ₗ[F] Matrix (Fin 21) (Fin 21) F),
      A₀ᵀ = A₀ ∧ (∀ x, (A₁ x)ᵀ = A₁ x) ∧ ∀ x, (A₀ + A₁ x).det = pfOn univ x) ∧
    ∀ {k : ℕ} (A₀ : Matrix (Fin k) (Fin k) F)
      (A₁ : (Edge (2 * 3) → F) →ₗ[F] Matrix (Fin k) (Fin k) F),
      A₀ᵀ = A₀ → (∀ x, (A₁ x)ᵀ = A₁ x) → (∀ x, (A₀ + A₁ x).det = pfOn univ x) → 21 ≤ k :=
  ⟨sdc_pf6_le h2, fun _ _ hs₀ hs₁ hdet => sdc_pf6_ge h2 hs₀ hs₁ hdet⟩

/-- **`11 ≤ dc(pf_6) ≤ 12`.** -/
theorem dc_pf6_bounds :
    (∃ (A₀ : Matrix (Fin 12) (Fin 12) F)
      (A₁ : (Edge (2 * 3) → F) →ₗ[F] Matrix (Fin 12) (Fin 12) F),
      ∀ x, (A₀ + A₁ x).det = pfOn univ x) ∧
    ∀ {k : ℕ} (A₀ : Matrix (Fin k) (Fin k) F)
      (A₁ : (Edge (2 * 3) → F) →ₗ[F] Matrix (Fin k) (Fin k) F),
      (∀ x, (A₀ + A₁ x).det = pfOn univ x) → 11 ≤ k :=
  ⟨dc_pf6_le, fun _ _ hdet => dc_pf6_ge hdet⟩

end Pf6Exact

end Pfaffian
