/-
Lower bounds for the determinantal complexity of the Pfaffian.

Let `pf_{2n}` be the Pfaffian of the generic skew-symmetric `2 n × 2 n` matrix, a polynomial of
degree `n` in the `N = n (2 n - 1)` edge variables.  For a determinantal representation
`pf_{2n}(x) = det (A₀ + A₁ x)` of size `k`:

* it is regular (`Pfaffian/Height.lean`), so it has Schur data of size `h = k - 1`;
* on `K = ker b ∩ ker c` all sub-Pfaffians of size `2 n - 2` vanish (`subpf_zero`), so by
  torus degeneration the pivots of `K` contain no matching with `n - 1` edges
  (`no_matching`); with an Erdős–Gallai bound `B` this gives `dim K ≤ B`;
* for `n ≥ 3` the range of `y ↦ (b y, c y)` is totally isotropic, so `N - B ≤ h`, and for
  symmetric representations `2 (N - B) ≤ h`.

`dc_pf_ge`, `sdc_pf_ge`: `N - B + 1 ≤ k` and `2 (N - B) + 1 ≤ k`.  With the Erdős–Gallai
bounds for graphs on `6, 8, 10, 12, 14, 16` vertices:

| `n` | `N` | `B` | `dc ≥` | `sdc ≥` |
|-----|-----|-----|--------|---------|
| 3   | 15  | 5   | 11     | 21      |
| 4   | 28  | 13  | 16     | 31      |
| 5   | 45  | 24  | 22     | 43      |
| 6   | 66  | 38  | 29     | 57      |
| 7   | 91  | 55  | 37     | 73      |
| 8   | 120 | 78  | 43     | 85      |
-/
import Pfaffian.Height
import Hafnian.Main7
import Hafnian.Shift
import PermN.SchurHom

open Matrix Finset Module Polynomial PermN

set_option linter.unusedSectionVars false

noncomputable section

namespace Pfaffian

open Hafnian

variable {F : Type*} [Field F]

/-! ### The Pfaffian as a function -/

section Fun

variable {m : ℕ}

theorem pfOn_mem (R : Finset (Fin m)) :
    (pfOn R : (Edge m → F) → F) ∈ Gen.polyAlg (Edge m) F := by
  have : (pfOn R : (Edge m → F) → F) = ∑ A ∈ PMs R,
      algebraMap F ((Edge m → F) → F) (sgn A : F) * ∏ e ∈ A, Gen.coord e := by
    funext z
    simp [pfOn, Gen.coord, Finset.sum_apply, Finset.prod_apply]
  rw [this]
  exact sum_mem fun A _ =>
    mul_mem (Subalgebra.algebraMap_mem _ _) (prod_mem fun e _ => Gen.coord_mem e)

theorem pfOn_hom (R : Finset (Fin m)) :
    Gen.Hom wS 0 (WR R) (pfOn R : (Edge m → F) → F) := by
  intro t z
  rw [pow_zero, one_mul, τ_eq]
  exact pfOn_torus R _ t z

theorem pf_smul (n : ℕ) (t : F) (x : Edge (2 * n) → F) :
    pfOn univ (t • x) = t ^ n * pfOn univ x := by
  rw [pfOn_smul, Finset.card_univ, Fintype.card_fin]
  congr 2
  omega

theorem pf_zero {n : ℕ} (hn : 1 ≤ n) : pfOn univ (0 : Edge (2 * n) → F) = 0 := by
  have h := pf_smul n (0 : F) 0
  rw [zero_smul, zero_pow (by omega), zero_mul] at h
  exact h

/-- A pair of vertices is the pair of ends of an edge. -/
theorem exists_edge_of_card_two (T : Finset (Fin m)) (hT : T.card = 2) :
    ∃ e₀ : Edge m, ends e₀ = T := by
  obtain ⟨r, hr⟩ := exists_emb T hT
  refine ⟨edgeEmb r ⟨(0, 1), by decide⟩, ?_⟩
  refine Finset.eq_of_subset_of_card_le (hr ▸ ends_edgeEmb_subset r _) ?_
  rw [hT, card_ends]

theorem isPM_verts {M : Finset (Edge m)} (hM : IsMatching M) : IsPM (verts M) M := by
  constructor
  · intro e he v hv
    exact mem_verts.mpr ⟨e, he, hv⟩
  · intro v hv
    obtain ⟨e, he, hve⟩ := mem_verts.mp hv
    refine ⟨e, ⟨he, hve⟩, ?_⟩
    rintro f ⟨hf, hvf⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hM f hf e he hne) hvf hve

end Fun

/-! ### Sub-Pfaffians vanish on the endpoint kernel -/

section Grad

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
  (b c : (Edge (2 * n) → F) →ₗ[F] (ι → F)) (D : (Edge (2 * n) → F) →ₗ[F] Matrix ι ι F)
  {z : Edge (2 * n) → F} (hbz : b z = 0) (hcz : c z = 0) {r : ℕ}
  (htop : ∀ y, tri (b y) (D y ^ (r + 1)) (c y) = pfOn univ y)

include hbz hcz htop in
theorem subpf_zero [Infinite F] (e₀ : Edge (2 * n)) : pfOn (univ \ ends e₀) z = 0 := by
  set y : Edge (2 * n) → F := Pi.single e₀ 1 with hy
  set ε : F := (-1) ^ between (univ \ ends e₀) e₀ with hε
  obtain ⟨R, hR⟩ := line_expand b c D hbz hcz (r + 1) y
  have hl : ∀ lam : F, pfOn univ (z + lam • y) = lam ^ 2 *
      (tri (b y) (D z ^ (r + 1)) (c y) + lam * tri (b y) (S1 (D z) (D y) (r + 1)) (c y)
        + lam ^ 2 * R.eval lam) := fun lam => (htop _).symm.trans (hR lam)
  obtain ⟨-, h1, -⟩ := coeffs_low (pfOn univ z) (ε * pfOn (univ \ ends e₀) z) 0 _ _ R
    (fun x => by
      rw [← hl x, hy, pfOn_line univ e₀ (Finset.subset_univ _) z x]
      ring)
  have hεne : ε ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  exact (mul_eq_zero.mp h1).resolve_left hεne

end Grad

/-! ### No large matchings among the pivots -/

section Pivots

variable {n : ℕ}

theorem no_matching [Infinite F] (hn : 1 ≤ n) (K : Submodule F (Edge (2 * n) → F))
    (hK : ∀ z ∈ K, ∀ e₀ : Edge (2 * n), pfOn (univ \ ends e₀) z = 0) :
    ¬ HasMatching (Gen.pivots wS K) (n - 1) := by
  classical
  rintro ⟨M, hMS, hcard, hM⟩
  have hfree : (free M).card = 2 := by
    have := hM.card_free
    omega
  obtain ⟨e₀, he₀⟩ := exists_edge_of_card_two (free M) hfree
  have hv : univ \ ends e₀ = verts M := by
    rw [he₀, free, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]
  have h := Gen.torus wS wS_injective K (pfOn_mem (univ \ ends e₀)) (pfOn_hom _)
    (fun z hz => hK z hz e₀) (ind M)
  rw [sum_ind hMS, hv, pfOn_ind _ _ (by rw [hM.card_verts]), if_pos (isPM_verts hM)] at h
  rcases sgn_eq_one_or M with hs | hs <;> rw [hs] at h <;> norm_num at h

/-- **Dimension bound** for a subspace on which the sub-Pfaffians vanish. -/
theorem finrank_le [Infinite F] (hn : 1 ≤ n) (K : Submodule F (Edge (2 * n) → F))
    (hK : ∀ z ∈ K, ∀ e₀ : Edge (2 * n), pfOn (univ \ ends e₀) z = 0) (B : ℕ)
    (hB : ∀ T : Finset (Edge (2 * n)), ¬ HasMatching T (n - 1) → T.card ≤ B) :
    finrank F K ≤ B :=
  (Gen.finrank_le_card_pivots wS K).trans (hB _ (no_matching hn K hK))

end Pivots

/-! ### Regular representations -/

section Regular

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem card_ge_aux [Infinite F] (hn : 3 ≤ n)
    (S : SchurDataV (pfOn univ : (Edge (2 * n) → F) → F) n ι) (B : ℕ)
    (hB : ∀ T : Finset (Edge (2 * n)), ¬ HasMatching T (n - 1) → T.card ≤ B) :
    finrank F ↥(LinearMap.ker S.b ⊓ LinearMap.ker S.c : Submodule F (Edge (2 * n) → F)) ≤ B ∧ ∀ y, S.b y ⬝ᵥ S.c y = 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 3 := ⟨n - 3, by omega⟩
  have htop : ∀ y, tri (S.b y) (S.D y ^ (r + 1)) (S.c y) = pfOn univ y := fun y => S.htop y
  refine ⟨finrank_le (by omega) _ (fun z hz e₀ => subpf_zero S.b S.c S.D
    (LinearMap.mem_ker.mp (Submodule.mem_inf.mp hz).1)
    (LinearMap.mem_ker.mp (Submodule.mem_inf.mp hz).2) htop e₀) B hB, fun y => ?_⟩
  simpa using S.hlow 0 (by omega) y

/-- The size of the Schur data of a representation of `pf_{2n}` is at least `N - B`. -/
theorem card_ge [Infinite F] (hn : 3 ≤ n)
    (S : SchurDataV (pfOn univ : (Edge (2 * n) → F) → F) n ι) (B : ℕ)
    (hB : ∀ T : Finset (Edge (2 * n)), ¬ HasMatching T (n - 1) → T.card ≤ B) :
    Fintype.card (Edge (2 * n)) ≤ B + Fintype.card ι := by
  obtain ⟨hK, hQ0⟩ := card_ge_aux hn S B hB
  have hiso := finrank_le_of_isotropic (LinearMap.range (Φ S.b S.c)) (by
    rintro _ ⟨y, rfl⟩ _ ⟨y', rfl⟩
    show S.b y ⬝ᵥ S.c y' + S.b y' ⬝ᵥ S.c y = 0
    have e := hQ0 (y + y')
    simp only [map_add, add_dotProduct, dotProduct_add] at e
    linear_combination e - hQ0 y - hQ0 y')
  have hrn := LinearMap.finrank_range_add_finrank_ker (Φ S.b S.c)
  have hker : LinearMap.ker (Φ S.b S.c) = LinearMap.ker S.b ⊓ LinearMap.ker S.c :=
    LinearMap.ker_prod _ _
  rw [hker, Module.finrank_fintype_fun_eq_card] at hrn
  omega

/-- The size of the symmetric Schur data of a representation of `pf_{2n}` is at least
`2 (N - B)`. -/
theorem card_ge_symm [Infinite F] (h2 : (2 : F) ≠ 0) (hn : 3 ≤ n)
    (S : SchurDataV (pfOn univ : (Edge (2 * n) → F) → F) n ι) (M : Matrix ι ι F) (hM : Mᵀ = M)
    (hinj : Function.Injective M.mulVec) (hcM : ∀ y, S.c y = M *ᵥ S.b y) (B : ℕ)
    (hB : ∀ T : Finset (Edge (2 * n)), ¬ HasMatching T (n - 1) → T.card ≤ B) :
    2 * Fintype.card (Edge (2 * n)) ≤ 2 * B + Fintype.card ι := by
  obtain ⟨hK, hQ0⟩ := card_ge_aux hn S B hB
  have hA := range_Φ_le_Gam S.b S.c M hcM
  have hpair := sym_pair_bound h2 M hM hinj _ _ hA hA (by
    rintro _ ⟨y, rfl⟩ _ ⟨y', rfl⟩
    show S.b y ⬝ᵥ S.c y' + S.b y' ⬝ᵥ S.c y = 0
    have e := hQ0 (y + y')
    simp only [map_add, add_dotProduct, dotProduct_add] at e
    linear_combination e - hQ0 y - hQ0 y')
  have hrn := LinearMap.finrank_range_add_finrank_ker (Φ S.b S.c)
  have hker : LinearMap.ker (Φ S.b S.c) = LinearMap.ker S.b ⊓ LinearMap.ker S.c :=
    LinearMap.ker_prod _ _
  rw [hker, Module.finrank_fintype_fun_eq_card] at hrn
  omega

end Regular

/-! ### Representations by matrices of polynomials -/

section Rep

variable {m : ℕ}

/-- The matrix of polynomials `A₀ + ∑ x_e A₁(E_e)`. -/
def polyMat {k : ℕ} (A₀ : Matrix (Fin k) (Fin k) F)
    (A₁ : (Edge m → F) →ₗ[F] Matrix (Fin k) (Fin k) F) :
    Matrix (Fin k) (Fin k) (MvPolynomial (Edge m) F) :=
  Matrix.of fun a b => MvPolynomial.C (A₀ a b)
    + ∑ e, MvPolynomial.X e * MvPolynomial.C (A₁ (Pi.single e 1) a b)

theorem polyMat_eval {k : ℕ} (A₀ : Matrix (Fin k) (Fin k) F)
    (A₁ : (Edge m → F) →ₗ[F] Matrix (Fin k) (Fin k) F) (v : Edge m → F) :
    (polyMat A₀ A₁).map (MvPolynomial.eval v) = A₀ + A₁ v := by
  classical
  have hv : v = ∑ e, v e • (Pi.single e 1 : Edge m → F) := by
    funext e
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum]
  ext a b
  simp [polyMat, Matrix.sum_apply]

theorem polyMat_const {k : ℕ} (A₀ : Matrix (Fin k) (Fin k) F)
    (A₁ : (Edge m → F) →ₗ[F] Matrix (Fin k) (Fin k) F) :
    (polyMat A₀ A₁).map MvPolynomial.constantCoeff = A₀ := by
  ext a b
  simp [polyMat]

theorem eval_pfOn (R : Finset (Fin m)) (v : Edge m → F) :
    MvPolynomial.eval v (pfOn R (Xe m F)) = pfOn R v := by
  rw [map_pfOn]
  simp [Xe]

theorem polyMat_det [Infinite F] {k : ℕ} (A₀ : Matrix (Fin k) (Fin k) F)
    (A₁ : (Edge m → F) →ₗ[F] Matrix (Fin k) (Fin k) F)
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) :
    (polyMat A₀ A₁).det = pfOn univ (Xe m F) := by
  apply MvPolynomial.funext
  intro v
  rw [RingHom.map_det, RingHom.mapMatrix_apply, polyMat_eval, hdet, eval_pfOn]

theorem polyMat_symm {k : ℕ} (A₀ : Matrix (Fin k) (Fin k) F)
    (A₁ : (Edge m → F) →ₗ[F] Matrix (Fin k) (Fin k) F) (hsym₀ : A₀ᵀ = A₀)
    (hsym₁ : ∀ x, (A₁ x)ᵀ = A₁ x) : (polyMat A₀ A₁)ᵀ = polyMat A₀ A₁ := by
  refine Matrix.ext fun a b => ?_
  simp only [transpose_apply, polyMat, Matrix.of_apply]
  rw [show A₀ b a = A₀ a b from congrFun (congrFun hsym₀ a) b]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [show A₁ (Pi.single e 1) b a = A₁ (Pi.single e 1) a b from
    congrFun (congrFun (hsym₁ _) a) b]

/-- The sub-Pfaffians of size `2 n - 2` lie in every ideal that contains the partial
derivatives of the Pfaffian. -/
theorem subpf_mem {n : ℕ} (𝔭 : Ideal (MvPolynomial (Edge (2 * n)) F))
    (hder : ∀ e, MvPolynomial.pderiv e (pfOn univ (Xe (2 * n) F)) ∈ 𝔭)
    (R : Finset (Fin (2 * n))) (hR : R.card + 2 = 2 * n) : pfOn R (Xe (2 * n) F) ∈ 𝔭 := by
  classical
  have hc : Rᶜ.card = 2 := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨e₀, he₀⟩ := exists_edge_of_card_two Rᶜ hc
  have hR' : univ \ ends e₀ = R := by
    rw [he₀]
    ext v
    simp
  have h := hder e₀
  rw [pderiv_pfOn, hR'] at h
  have hsq : ((-1 : MvPolynomial (Edge (2 * n)) F) ^ between R e₀) *
      ((-1) ^ between R e₀) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have := 𝔭.mul_mem_left ((-1 : MvPolynomial (Edge (2 * n)) F) ^ between R e₀) h
  rwa [← mul_assoc, hsq, one_mul] at this

/-- **Every representation of `pf_{2n}` is regular** (`n ≥ 2`). -/
theorem regular_of_rep [Infinite F] {n : ℕ} (hn : 2 ≤ n) {k : ℕ}
    (A₀ : Matrix (Fin k) (Fin k) F) (A₁ : (Edge (2 * n) → F) →ₗ[F] Matrix (Fin k) (Fin k) F)
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) : A₀.rank + 1 = k := by
  have hlt : A₀.rank < k := by
    apply PermN.rank_lt_of_det_eq_zero
    have := hdet 0
    rw [map_zero, add_zero] at this
    rw [this, pf_zero (by omega)]
  by_contra hne
  have hrank : ((polyMat A₀ A₁).map MvPolynomial.constantCoeff).rank + 2 ≤ k := by
    rw [polyMat_const]; omega
  obtain ⟨𝔭, hp, hht, hder⟩ := PermN.Det.corank_two_height _ hrank
  rw [polyMat_det A₀ A₁ hdet] at hder
  have h6 := height_ge_six_of_subpf hn 𝔭 (subpf_mem 𝔭 hder)
  have := h6.trans hht
  norm_num at this

/-- **Every symmetric representation of `pf_{2n}` is regular** (`n ≥ 2`). -/
theorem regular_of_symm_rep [Infinite F] (h2 : (2 : F) ≠ 0) {n : ℕ} (hn : 2 ≤ n) {k : ℕ}
    (A₀ : Matrix (Fin k) (Fin k) F) (A₁ : (Edge (2 * n) → F) →ₗ[F] Matrix (Fin k) (Fin k) F)
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ x, (A₁ x)ᵀ = A₁ x)
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) : A₀.rank + 1 = k := by
  have hlt : A₀.rank < k := by
    apply PermN.rank_lt_of_det_eq_zero
    have := hdet 0
    rw [map_zero, add_zero] at this
    rw [this, pf_zero (by omega)]
  by_contra hne
  have hrank : ((polyMat A₀ A₁).map MvPolynomial.constantCoeff).rank + 2 ≤ k := by
    rw [polyMat_const]; omega
  obtain ⟨𝔭, hp, hht, hder⟩ :=
    PermN.Det.corank_two_height_symm h2 _ (polyMat_symm A₀ A₁ hsym₀ hsym₁) hrank
  rw [polyMat_det A₀ A₁ hdet] at hder
  have h6 := height_ge_six_of_subpf hn 𝔭 (subpf_mem 𝔭 hder)
  have := h6.trans hht
  norm_num at this

end Rep

/-! ### Main theorems -/

section Main

variable {n : ℕ}

/-- **Lower bound for the determinantal complexity of `pf_{2n}`**, given an Erdős–Gallai
bound `B` for graphs on `2 n` vertices without a matching of size `n - 1`. -/
theorem dc_pf_ge [Infinite F] (hn : 3 ≤ n) (B : ℕ)
    (hB : ∀ T : Finset (Edge (2 * n)), ¬ HasMatching T (n - 1) → T.card ≤ B) {k : ℕ}
    (A₀ : Matrix (Fin k) (Fin k) F) (A₁ : (Edge (2 * n) → F) →ₗ[F] Matrix (Fin k) (Fin k) F)
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) :
    Fintype.card (Edge (2 * n)) + 1 ≤ B + k := by
  obtain ⟨ι, _, _, hcard, ⟨S⟩⟩ :=
    schur_normal_form_hom (V := Edge (2 * n) → F) (d := n) (by omega)
      (pfOn univ : (Edge (2 * n) → F) → F) (pf_smul n) A₀ A₁ hdet
      (regular_of_rep (by omega) A₀ A₁ hdet)
  have := card_ge hn S B hB
  omega

/-- **Lower bound for the symmetric determinantal complexity of `pf_{2n}`.** -/
theorem sdc_pf_ge [Infinite F] (h2 : (2 : F) ≠ 0) (hn : 3 ≤ n) (B : ℕ)
    (hB : ∀ T : Finset (Edge (2 * n)), ¬ HasMatching T (n - 1) → T.card ≤ B) {k : ℕ}
    (A₀ : Matrix (Fin k) (Fin k) F) (A₁ : (Edge (2 * n) → F) →ₗ[F] Matrix (Fin k) (Fin k) F)
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ x, (A₁ x)ᵀ = A₁ x)
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) :
    2 * Fintype.card (Edge (2 * n)) + 1 ≤ 2 * B + k := by
  obtain ⟨ι, _, _, hcard, S, M, hM, hinj, hcM, -⟩ :=
    symm_schur_normal_form (V := Edge (2 * n) → F) (d := n) h2 (by omega)
      (pfOn univ : (Edge (2 * n) → F) → F) (pf_smul n) A₀ A₁ hsym₀ hsym₁ hdet
      (regular_of_symm_rep h2 (by omega) A₀ A₁ hsym₀ hsym₁ hdet)
  have := card_ge_symm h2 hn S M hM hinj hcM B hB
  omega

end Main

end Pfaffian
