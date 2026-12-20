/-
The Krylov chain for the Pfaffian: `dc(pf_{2n}) ≥ 9 n - 14` and `sdc(pf_{2n}) ≥ 18 n - 29`
for `n ≥ 12`.

Write `n = r + 3` and let `K = ker b ∩ ker c` for Schur data of a representation of `pf_{2n}`.

* `chain_bound`: an abstract Krylov chain.  If a nonsingular symmetric matrix `M` and a matrix
  `A` satisfy `⟪Aⁱ b y, Aʲ b y'⟫_M = Q (i + j) y y'` with `Q k = 0` for `k ≤ r` and the
  `R × R` matrix `Q (r + 1) (x i) (x k)` nonsingular, then `2 dim (range b) + R r ≤ h`.
* `hpf`: the second derivatives of `pf_{2n}`, as signed sub-Pfaffians of size `2 n - 4`.  For
  `z ∈ K` they are the symmetrized coefficients `tri (b p) (D z ^ (r + 1)) (c q) + (p ↔ q)`.
* If the pivots of `K` contain a matching of size `n - 2`, torus degeneration gives `z ∈ K`
  where the Hessian on the six edges among the four free vertices is nonsingular (it is the
  Hessian of `pf_4`, a signed permutation matrix).
* Symmetric representations: the chain with `A = D(z)ᵀ` gives `h ≥ 2 (N - dim K) + 6 r`.
  General representations: the doubled data `b̃ = (b, c)`, `M̃ = swap`, `Ã = diag(D(z)ᵀ, D(z))`
  give `2 h ≥ 2 (N - dim K) + 6 r`.
* Otherwise `dim K ≤ B₂`, the Erdős–Gallai bound for matchings of size `n - 2`, and the
  isotropy bounds `h ≥ N - dim K`, `h ≥ 2 (N - dim K)` apply.
-/
import Pfaffian.General
import PermN.DetGen

open Matrix Finset Module

set_option linter.unusedSectionVars false

noncomputable section

namespace Pfaffian

open Hafnian PermN PermN.DetGen

/-! ### The abstract Krylov chain -/

section Chain

variable {F : Type*} [Field F] {κ : Type} [Fintype κ] [DecidableEq κ]
  {V : Type*} [AddCommGroup V] [Module F V]

theorem chain_bound (h2 : (2 : F) ≠ 0) (M : Matrix κ κ F) (hM : Mᵀ = M)
    (hinj : Function.Injective M.mulVec) (b : V →ₗ[F] (κ → F)) (A : Matrix κ κ F)
    (Q : ℕ → V → V → F)
    (hQ : ∀ i j y y', ((A ^ i) *ᵥ b y) ⬝ᵥ (M *ᵥ ((A ^ j) *ᵥ b y')) = Q (i + j) y y')
    (r : ℕ) (hlow : ∀ k ≤ r, ∀ y y', Q k y y' = 0)
    {R : Type} [Fintype R] [DecidableEq R] (x : R → V)
    (hG : (Matrix.of fun i k => Q (r + 1) (x i) (x k)).det ≠ 0) :
    2 * finrank F (LinearMap.range b) + Fintype.card R * r ≤ Fintype.card κ := by
  -- `U ⊥ W_r`
  have hperp : W b A r ≤ perpB b M :=
    W_le _ _ _ fun i hi y' y => by
      have := hQ 0 i y y'
      rw [pow_zero, one_mulVec, zero_add] at this
      rw [this]
      exact hlow i hi y y'
  have hUW : finrank F (LinearMap.range b) + finrank F (W b A r) ≤ Fintype.card κ :=
    pair_bound h2 M hM hinj _ _ fun _ ⟨y, hy⟩ w hw => by
      rw [← hy]; exact hperp hw y
  -- independence modulo `W_{j-1}`
  have hind : ∀ j, 1 ≤ j → j ≤ r → ∀ lam : R → F,
      (A ^ j) *ᵥ b (∑ k, lam k • x k) ∈ W b A (j - 1) → lam = 0 := by
    intro j hj1 hjr lam hmem
    have hmem' : (A ^ (r + 1)) *ᵥ b (∑ k, lam k • x k) ∈ W b A r := by
      have := map_W b A (r + 1 - j) (j - 1) (Submodule.mem_map_of_mem hmem)
      rw [show j - 1 + (r + 1 - j) = r by omega] at this
      simpa [mulVec_mulVec, ← pow_add, show r + 1 - j + j = r + 1 by omega] using this
    apply Matrix.eq_zero_of_mulVec_eq_zero hG
    funext i
    have e := hperp hmem' (x i)
    rw [show b (x i) = (A ^ 0) *ᵥ b (x i) by simp] at e
    simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, dotProduct_sum,
      dotProduct_smul, hQ, zero_add, smul_eq_mul] at e
    simp only [mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← e]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  -- the chain grows by `|R|` at each step
  have hstep : ∀ j, 1 ≤ j → j ≤ r →
      finrank F (W b A (j - 1)) + Fintype.card R ≤ finrank F (W b A j) := by
    intro j hj1 hjr
    set v : R → κ → F := fun k => (A ^ j) *ᵥ b (x k) with hv
    have hcomb : ∀ lam : R → F, ∑ k, lam k • v k = (A ^ j) *ᵥ b (∑ k, lam k • x k) := by
      intro lam
      simp [hv, map_sum, map_smul, mulVec_sum, mulVec_smul]
    have hli : LinearIndependent F v := by
      rw [Fintype.linearIndependent_iff]
      intro lam hlam
      have := hind j hj1 hjr lam (by rw [← hcomb, hlam]; exact Submodule.zero_mem _)
      intro k; rw [this]; rfl
    have hdisj : W b A (j - 1) ⊓ Submodule.span F (Set.range v) = ⊥ := by
      rw [eq_bot_iff]
      rintro y ⟨hy1, hy2⟩
      obtain ⟨lam, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hy2
      rw [hcomb] at hy1 ⊢
      rw [hind j hj1 hjr lam hy1]
      simp
    have hsup : W b A (j - 1) ⊔ Submodule.span F (Set.range v) ≤ W b A j :=
      sup_le (W_mono _ _ (by omega)) (Submodule.span_le.mpr (by
        rintro _ ⟨k, rfl⟩
        exact mem_W b A le_rfl _))
    have e1 := Submodule.finrank_sup_add_finrank_inf_eq (W b A (j - 1))
      (Submodule.span F (Set.range v))
    rw [hdisj, finrank_bot, finrank_span_eq_card hli] at e1
    have e2 := Submodule.finrank_mono hsup
    omega
  have hchain : ∀ j, j ≤ r →
      finrank F (LinearMap.range b) + Fintype.card R * j ≤ finrank F (W b A j) := by
    intro j
    induction j with
    | zero => intro _; simpa using Submodule.finrank_mono (range_le_W b A 0)
    | succ j ih =>
      intro hj
      have h1 := hstep (j + 1) (by omega) hj
      have h2 := ih (by omega)
      rw [show j + 1 - 1 = j by omega] at h1
      rw [Nat.mul_succ]
      omega
  have := hchain r le_rfl
  omega

end Chain

/-! ### Second derivatives of the Pfaffian -/

section Hess

variable {F : Type*} [Field F] {n : ℕ}

/-- The second derivative `∂_p ∂_q pf_{2n}`: a signed sub-Pfaffian of size `2 n - 4` if `p` and
`q` are disjoint, and `0` otherwise. -/
def hpf (p q : Edge (2 * n)) : (Edge (2 * n) → F) → F :=
  if ends q ⊆ univ \ ends p then fun z =>
    ((-1) ^ between (univ \ ends p) p * (-1) ^ between ((univ \ ends p) \ ends q) q : F) *
      pfOn ((univ \ ends p) \ ends q) z
  else 0

theorem pf_two (p q : Edge (2 * n)) (z : Edge (2 * n) → F) (lam mu : F) :
    pfOn univ (z + mu • Pi.single q 1 + lam • Pi.single p 1) = pfOn univ z
      + mu * ((-1) ^ between (univ \ ends q) q * pfOn (univ \ ends q) z)
      + lam * ((-1) ^ between (univ \ ends p) p * pfOn (univ \ ends p) z)
      + lam * mu * hpf p q z := by
  classical
  rw [pfOn_line univ p (Finset.subset_univ _), pfOn_line univ q (Finset.subset_univ _)]
  by_cases h : ends q ⊆ univ \ ends p
  · rw [pfOn_line (univ \ ends p) q h, hpf, if_pos h]
    ring
  · have hc : pfOn (univ \ ends p) (z + mu • Pi.single q 1) = pfOn (univ \ ends p) z := by
      refine pfOn_congr _ fun e he => ?_
      have hne : e ≠ q := by rintro rfl; exact h he
      simp [hne]
    rw [hc, hpf, if_neg h]
    simp only [Pi.zero_apply]
    ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (b c : (Edge (2 * n) → F) →ₗ[F] (ι → F)) (D : (Edge (2 * n) → F) →ₗ[F] Matrix ι ι F)
  {z : Edge (2 * n) → F} (hbz : b z = 0) (hcz : c z = 0) {r : ℕ}
  (htop : ∀ y, tri (b y) (D y ^ (r + 1)) (c y) = pfOn univ y)

include hbz hcz htop in
theorem tri_diag_zero [Infinite F] (p : Edge (2 * n)) :
    tri (b (Pi.single p 1)) (D z ^ (r + 1)) (c (Pi.single p 1)) = 0 := by
  obtain ⟨R, hR⟩ := line_expand b c D hbz hcz (r + 1) (Pi.single p 1)
  obtain ⟨-, -, h2⟩ := coeffs_low (pfOn univ z)
    ((-1) ^ between (univ \ ends p) p * pfOn (univ \ ends p) z) 0
    (tri (b (Pi.single p 1)) (D z ^ (r + 1)) (c (Pi.single p 1)))
    (tri (b (Pi.single p 1)) (S1 (D z) (D (Pi.single p 1)) (r + 1)) (c (Pi.single p 1))) R
    (fun x => by
      have h1 := pfOn_line univ p (Finset.subset_univ _) z x
      rw [← htop, hR x] at h1
      linear_combination -h1)
  exact h2.symm

include hbz hcz htop in
/-- **The Hessian of `pf_{2n}` on the endpoint kernel.** -/
theorem hpf_eq [Infinite F] (p q : Edge (2 * n)) :
    hpf p q z = tri (b (Pi.single p 1)) (D z ^ (r + 1)) (c (Pi.single q 1))
      + tri (b (Pi.single q 1)) (D z ^ (r + 1)) (c (Pi.single p 1)) := by
  set y : Edge (2 * n) → F := Pi.single p 1 + Pi.single q 1 with hy
  obtain ⟨R, hR⟩ := line_expand b c D hbz hcz (r + 1) y
  obtain ⟨-, -, h2⟩ := coeffs_low (pfOn univ z)
    ((-1) ^ between (univ \ ends q) q * pfOn (univ \ ends q) z
      + (-1) ^ between (univ \ ends p) p * pfOn (univ \ ends p) z) (hpf p q z)
    (tri (b y) (D z ^ (r + 1)) (c y)) (tri (b y) (S1 (D z) (D y) (r + 1)) (c y)) R
    (fun x => by
      have e := pf_two p q z x x
      have e' : z + x • y = z + x • Pi.single q 1 + x • Pi.single p 1 := by
        rw [hy, smul_add]; abel
      rw [← e', ← htop, hR x] at e
      linear_combination -e)
  have hp := tri_diag_zero b c D hbz hcz htop p
  have hq := tri_diag_zero b c D hbz hcz htop q
  rw [h2]
  simp only [hy, map_add, tri_add_left, tri_add_right] at hp hq ⊢
  linear_combination hp + hq

end Hess

/-! ### A nonsingular Hessian among the pivots -/

section Torus

variable {F : Type*} [Field F] {n : ℕ}

theorem det_mem_gen {σ : Type*} [Fintype σ] [DecidableEq σ] {κ : Type*} [Fintype κ]
    [DecidableEq κ] (g : κ → κ → (σ → F) → F) (hg : ∀ i j, g i j ∈ Gen.polyAlg σ F) :
    (fun z => det (Matrix.of fun i j => g i j z)) ∈ Gen.polyAlg σ F := by
  have : (fun z => det (Matrix.of fun i j => g i j z))
      = ∑ π : Equiv.Perm κ, ((Equiv.Perm.sign π : ℤ) : (σ → F) → F) * ∏ i, g (π i) i := by
    funext z
    simp [Matrix.det_apply', Finset.sum_apply, Finset.prod_apply]
  rw [this]
  exact sum_mem fun π _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => hg _ _)

theorem det_hom_gen {σ : Type*} [Fintype σ] [DecidableEq σ] (w : σ → ℕ) {κ : Type*}
    [Fintype κ] [DecidableEq κ] (g : κ → κ → (σ → F) → F) (wP wQ : κ → ℕ) (W : ℕ)
    (hg : ∀ i j, Gen.Hom w (wP i + wQ j) W (g i j)) :
    Gen.Hom w (∑ i, wP i + ∑ j, wQ j) (W * Fintype.card κ)
      (fun z => det (Matrix.of fun i j => g i j z)) := by
  intro t z
  show t ^ (∑ i, wP i + ∑ j, wQ j) * det (Matrix.of fun i j => g i j (Gen.τ w t z))
    = t ^ (W * Fintype.card κ) * det (Matrix.of fun i j => g i j z)
  have e1 : t ^ (∑ i, wP i + ∑ j, wQ j) * det (Matrix.of fun i j => g i j (Gen.τ w t z))
      = det (Matrix.of fun i j => t ^ wP i *
          (Matrix.of fun i j => t ^ wQ j * (Matrix.of fun i j => g i j (Gen.τ w t z)) i j) i j) := by
    rw [det_mul_column, det_mul_row, pow_add, Finset.prod_pow_eq_pow_sum,
      Finset.prod_pow_eq_pow_sum]
    ring
  have e2 : (Matrix.of fun i j => t ^ wP i *
          (Matrix.of fun i j => t ^ wQ j * (Matrix.of fun i j => g i j (Gen.τ w t z)) i j) i j)
      = t ^ W • (Matrix.of fun i j => g i j z) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    have := hg i j t z
    rw [pow_add] at this
    linear_combination this
  rw [e1, e2, det_smul, pow_mul]

theorem hpf_mem (p q : Edge (2 * n)) : (hpf p q : (Edge (2 * n) → F) → F) ∈ Gen.polyAlg _ F := by
  unfold hpf
  split_ifs
  · exact Subalgebra.smul_mem _ (pfOn_mem _) _
  · exact Subalgebra.zero_mem _

theorem wS_eq_WR (e : Edge (2 * n)) : wS e = WR (ends e) := by
  rw [WR, sum_ends]; rfl

theorem hpf_hom (p q : Edge (2 * n)) :
    Gen.Hom wS (wS p + wS q) (WR (univ : Finset (Fin (2 * n)))) (hpf p q : (Edge (2 * n) → F) → F) := by
  classical
  unfold hpf
  split_ifs with h
  · intro t z
    have hh := pfOn_hom (F := F) ((univ \ ends p) \ ends q) t z
    rw [pow_zero, one_mul] at hh
    have e1 : WR (univ : Finset (Fin (2 * n))) = WR (univ \ ends p) + WR (ends p) :=
      (Finset.sum_sdiff (Finset.subset_univ _)).symm
    have e2 : WR (univ \ ends p) = WR ((univ \ ends p) \ ends q) + WR (ends q) :=
      (Finset.sum_sdiff h).symm
    show t ^ (wS p + wS q) * (_ * pfOn _ (Gen.τ wS t z)) = t ^ _ * (_ * pfOn _ z)
    rw [e1, e2, wS_eq_WR, wS_eq_WR]
    rw [show WR ((univ \ ends p) \ ends q) + WR (ends q) + WR (ends p)
      = (WR (ends p) + WR (ends q)) + WR ((univ \ ends p) \ ends q) by ring, pow_add, hh]
    ring
  · intro t z
    simp

theorem ends_edgeEmb {m : ℕ} (ρ : Fin 4 ↪o Fin m) (e : Edge 4) :
    ends (edgeEmb ρ e) = (ends e).map ρ.toEmbedding := by
  ext v
  constructor
  · intro hv
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp (ends_edgeEmb_subset ρ e hv)
    exact Finset.mem_map_of_mem _ ((mem_ends_edgeEmb ρ e x).mp hv)
  · intro hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
    exact (mem_ends_edgeEmb ρ e x).mpr hx

theorem uniq4 : ∀ i : Edge 4, (univ.filter fun k : Edge 4 => Disjoint (ends i) (ends k)).card = 1 := by
  decide

/-- The complementary edge among four vertices. -/
def comp4 (i : Edge 4) : Edge 4 := (Finset.card_eq_one.mp (uniq4 i)).choose

theorem disj_iff (i k : Edge 4) : Disjoint (ends i) (ends k) ↔ k = comp4 i := by
  have h := (Finset.card_eq_one.mp (uniq4 i)).choose_spec
  have := Finset.ext_iff.mp h k
  simpa [comp4] using this

theorem comp4_comp4 (i : Edge 4) : comp4 (comp4 i) = i := by
  have h1 : Disjoint (ends i) (ends (comp4 i)) := (disj_iff i _).mpr rfl
  exact ((disj_iff (comp4 i) i).mp h1.symm).symm

/-- A matrix supported on the complementary pairs of edges of `K_4` is nonsingular. -/
theorem det_comp4_ne {H : Matrix (Edge 4) (Edge 4) F}
    (h0 : ∀ i k, k ≠ comp4 i → H i k = 0) (h1 : ∀ i, H i (comp4 i) ≠ 0) : H.det ≠ 0 := by
  have hHH : H * H = Matrix.diagonal fun i => H i (comp4 i) * H (comp4 i) i := by
    ext i k
    rw [Matrix.mul_apply, Finset.sum_eq_single (comp4 i)]
    · by_cases hik : i = k
      · subst hik; simp [comp4_comp4]
      · rw [Matrix.diagonal_apply_ne _ hik, h0 (comp4 i) k (by rw [comp4_comp4]; exact Ne.symm hik),
          mul_zero]
    · intro j _ hj; rw [h0 i j hj, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have : (H * H).det ≠ 0 := by
    rw [hHH, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      mul_ne_zero (h1 i) (by simpa [comp4_comp4] using h1 (comp4 i))
  rw [Matrix.det_mul] at this
  exact left_ne_zero_of_mul this

/-- **Torus degeneration of the Hessian.** If the pivots of `K` contain a matching of size
`n - 2`, there are six edges and a point of `K` where the Hessian of `pf_{2n}` on them is
nonsingular. -/
theorem exists_hess [Infinite F] (hn : 2 ≤ n) (K : Submodule F (Edge (2 * n) → F))
    (hM : HasMatching (Gen.pivots wS K) (n - 2)) :
    ∃ e : Edge 4 → Edge (2 * n), ∃ z ∈ K,
      (Matrix.of fun i k => (hpf (e i) (e k) : (Edge (2 * n) → F) → F) z).det ≠ 0 := by
  classical
  obtain ⟨M₀, hMS, hcard, hM₀⟩ := hM
  have hfree : (free M₀).card = 4 := by
    have h1 := hM₀.card_verts
    have h2 : (free M₀).card + (verts M₀).card = 2 * n := by
      rw [free, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin]
    omega
  obtain ⟨ρ, hρ⟩ := exists_emb (free M₀) hfree
  set e : Edge 4 → Edge (2 * n) := fun i => edgeEmb ρ i with he
  -- disjointness
  have hsub : ∀ i k, ends (e k) ⊆ univ \ ends (e i) ↔ Disjoint (ends i) (ends k) := by
    intro i k
    rw [Finset.subset_sdiff, he]
    simp only [ends_edgeEmb, Finset.disjoint_map, Finset.subset_univ, true_and]
    exact disjoint_comm
  have hverts : ∀ i k, Disjoint (ends i) (ends k) →
      (univ \ ends (e i)) \ ends (e k) = verts M₀ := by
    intro i k hik
    have hu : ends (e i) ∪ ends (e k) = free M₀ := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · rw [← hρ]
        exact Finset.union_subset (ends_edgeEmb_subset ρ i) (ends_edgeEmb_subset ρ k)
      · rw [hfree, Finset.card_union_of_disjoint, card_ends, card_ends]
        simpa [he, ends_edgeEmb, Finset.disjoint_map] using hik
    have hss : (univ \ ends (e i)) \ ends (e k) = univ \ (ends (e i) ∪ ends (e k)) := by
      ext v; simp [not_or]
    rw [hss, hu, free, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]
  set f : (Edge (2 * n) → F) → F :=
    fun z => (Matrix.of fun i k => (hpf (e i) (e k) : (Edge (2 * n) → F) → F) z).det with hf
  have hpoly : f ∈ Gen.polyAlg _ F := det_mem_gen _ fun i k => hpf_mem _ _
  have hhom := det_hom_gen wS (fun i k => (hpf (e i) (e k) : (Edge (2 * n) → F) → F))
    (fun i => wS (e i)) (fun k => wS (e k)) _ fun i k => hpf_hom (e i) (e k)
  -- the value at the indicator of `M₀`
  have hval : f (ind M₀) ≠ 0 := by
    apply det_comp4_ne
    · intro i k hk
      simp only [Matrix.of_apply, hpf]
      rw [if_neg (by rw [hsub, disj_iff]; exact hk)]
      rfl
    · intro i
      have hd : Disjoint (ends i) (ends (comp4 i)) := (disj_iff i _).mpr rfl
      simp only [Matrix.of_apply, hpf]
      rw [if_pos ((hsub i _).mpr hd), hverts i _ hd,
        pfOn_ind _ _ (by rw [hM₀.card_verts]), if_pos (isPM_verts hM₀)]
      refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) ?_
      rcases sgn_eq_one_or M₀ with hs | hs <;> rw [hs] <;> norm_num
  refine ⟨e, ?_⟩
  by_contra hall
  push Not at hall
  have := Gen.torus wS wS_injective K hpoly hhom hall (ind M₀)
  rw [sum_ind hMS] at this
  exact hval this

end Torus

/-! ### Symmetric representations -/

section Symm

variable {F : Type*} [Field F] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem card_edge4 : Fintype.card (Edge 4) = 6 := by
  rw [card_edge_eq]; rfl

theorem card_chain_symm [Infinite F] (h2 : (2 : F) ≠ 0) (hn : 3 ≤ n)
    (S : SchurDataV (pfOn univ : (Edge (2 * n) → F) → F) n ι) (M : Matrix ι ι F)
    (hM : Mᵀ = M) (hinj : Function.Injective M.mulVec) (hcM : ∀ y, S.c y = M *ᵥ S.b y)
    (hDM : ∀ z, S.D z * M = M * (S.D z)ᵀ) (B₁ B₂ : ℕ)
    (hB₁ : ∀ T : Finset (Edge (2 * n)), ¬ HasMatching T (n - 1) → T.card ≤ B₁)
    (hB₂ : ∀ T : Finset (Edge (2 * n)), ¬ HasMatching T (n - 2) → T.card ≤ B₂) :
    2 * Fintype.card (Edge (2 * n)) + 2 * min (3 * (n - 3)) (B₁ - B₂)
      ≤ 2 * B₁ + Fintype.card ι := by
  obtain ⟨hK1, -⟩ := card_ge_aux hn S B₁ hB₁
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 3 := ⟨n - 3, by omega⟩
  have htop : ∀ y, tri (S.b y) (S.D y ^ (r + 1)) (S.c y) = pfOn univ y := fun y => S.htop y
  set K : Submodule F (Edge (2 * (r + 3)) → F) := LinearMap.ker S.b ⊓ LinearMap.ker S.c with hK
  have hKb : ∀ z ∈ K, S.b z = 0 := fun z hz => LinearMap.mem_ker.mp hz.1
  have hKc : ∀ z ∈ K, S.c z = 0 := fun z hz => LinearMap.mem_ker.mp hz.2
  have hsym : ∀ z k (y y' : Edge (2 * (r + 3)) → F),
      tri (S.b y) (S.D z ^ k) (S.c y') = tri (S.b y') (S.D z ^ k) (S.c y) := by
    intro z k y y'
    have hN : (S.D z ^ k * M)ᵀ = S.D z ^ k * M := by
      rw [Matrix.transpose_mul, hM, Matrix.transpose_pow, ← pow_mul_M _ _ (hDM z)]
    simp only [tri, hcM, mulVec_mulVec]
    rw [dotProduct_mulVec, ← mulVec_transpose, hN, dotProduct_comm]
  have hlow0 : ∀ z ∈ K, ∀ k, k ≤ r → ∀ y y' : Edge (2 * (r + 3)) → F,
      tri (S.b y) (S.D z ^ k) (S.c y') = 0 := by
    intro z hz k hk y y'
    have e := pol_gen S.b S.c S.D (hKb z hz) (hKc z hz) (r := r)
      (fun k hk y => S.hlow k (by omega) y) k hk y y'
    rw [hsym z k y' y] at e
    have : (2 : F) * tri (S.b y) (S.D z ^ k) (S.c y') = 0 := by linear_combination e
    exact (mul_eq_zero.mp this).resolve_left h2
  have hkey : ∀ z i j (y y' : Edge (2 * (r + 3)) → F),
      ((S.D z)ᵀ ^ i *ᵥ S.b y) ⬝ᵥ (M *ᵥ ((S.D z)ᵀ ^ j *ᵥ S.b y'))
        = tri (S.b y) (S.D z ^ (i + j)) (S.c y') := by
    intro z i j y y'
    rw [tri, hcM, ← vecMul_transpose, ← dotProduct_mulVec]
    simp only [mulVec_mulVec]
    congr 2
    simp only [Matrix.transpose_pow, Matrix.transpose_transpose]
    rw [← pow_mul_M _ _ (hDM z) j, ← Matrix.mul_assoc, ← pow_add]
  have hKker : K = LinearMap.ker S.b := by
    refine inf_eq_left.mpr fun z hz => ?_
    rw [LinearMap.mem_ker] at hz ⊢
    rw [hcM, hz, mulVec_zero]
  have hrn := LinearMap.finrank_range_add_finrank_ker S.b
  rw [← hKker, Module.finrank_fintype_fun_eq_card] at hrn
  -- isotropy: the chain of length `0` at `z = 0`
  have hiso := chain_bound h2 M hM hinj S.b (S.D 0)ᵀ
    (fun k y y' => tri (S.b y) (S.D 0 ^ k) (S.c y')) (hkey 0) 0
    (fun k hk y y' => hlow0 0 (Submodule.zero_mem _) k (by omega) y y')
    (R := Fin 0) (fun i => i.elim0) (by simp)
  simp only [Fintype.card_fin, zero_mul, add_zero] at hiso
  by_cases hA : HasMatching (Gen.pivots wS K) (r + 3 - 2)
  · obtain ⟨e, z, hz, hdet⟩ := exists_hess (F := F) (by omega) K hA
    have hG : (Matrix.of fun i k => tri (S.b (Pi.single (e i) 1)) (S.D z ^ (r + 1))
        (S.c (Pi.single (e k) 1))).det ≠ 0 := by
      have hmat : (Matrix.of fun i k => tri (S.b (Pi.single (e i) 1)) (S.D z ^ (r + 1))
          (S.c (Pi.single (e k) 1)))
          = (2 : F)⁻¹ • Matrix.of fun i k => (hpf (e i) (e k) : (Edge (2 * (r + 3)) → F) → F) z := by
        ext i k
        rw [Matrix.smul_apply, Matrix.of_apply, Matrix.of_apply,
          hpf_eq S.b S.c S.D (hKb z hz) (hKc z hz) htop, hsym z (r + 1) (Pi.single (e k) 1),
          smul_eq_mul]
        field_simp
        ring
      rw [hmat, det_smul]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h2)) hdet
    have hch := chain_bound h2 M hM hinj S.b (S.D z)ᵀ
      (fun k y y' => tri (S.b y) (S.D z ^ k) (S.c y')) (hkey z) r
      (fun k hk y y' => hlow0 z hz k hk y y') (fun i => Pi.single (e i) 1) hG
    rw [card_edge4] at hch
    have : min (3 * (r + 3 - 3)) (B₁ - B₂) ≤ 3 * r := (min_le_left _ _).trans (by omega)
    omega
  · have hK2 : finrank F K ≤ B₂ := (Gen.finrank_le_card_pivots wS K).trans (hB₂ _ hA)
    have : min (3 * (r + 3 - 3)) (B₁ - B₂) ≤ B₁ - B₂ := min_le_right _ _
    omega

end Symm

/-! ### General representations: the doubled data -/

section Double

variable {F : Type*} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : Type*} [AddCommGroup V] [Module F V]

/-- `y ↦ (b y, c y)`. -/
def dbl (b c : V →ₗ[F] (ι → F)) : V →ₗ[F] (ι ⊕ ι → F) where
  toFun y := Sum.elim (b y) (c y)
  map_add' y y' := by funext s; cases s <;> simp
  map_smul' a y := by funext s; cases s <;> simp

theorem dbl_apply (b c : V →ₗ[F] (ι → F)) (y : V) : dbl b c y = Sum.elim (b y) (c y) := rfl

theorem ker_dbl (b c : V →ₗ[F] (ι → F)) :
    LinearMap.ker (dbl b c) = LinearMap.ker b ⊓ LinearMap.ker c := by
  ext y
  simp only [LinearMap.mem_ker, Submodule.mem_inf, dbl_apply]
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (Sum.inl i), funext fun i => congrFun h (Sum.inr i)⟩
  · rintro ⟨h1, h2⟩
    funext s
    cases s <;> simp [h1, h2]

/-- The swap matrix. -/
def swapM : Matrix (ι ⊕ ι) (ι ⊕ ι) F := Matrix.of fun s s' => if s' = s.swap then 1 else 0

theorem swapM_mulVec (v : ι ⊕ ι → F) : (swapM : Matrix (ι ⊕ ι) (ι ⊕ ι) F) *ᵥ v = fun s => v s.swap := by
  funext s
  simp [swapM, mulVec, dotProduct]

theorem swapM_transpose : (swapM : Matrix (ι ⊕ ι) (ι ⊕ ι) F)ᵀ = swapM := by
  ext s s'
  simp only [swapM, Matrix.transpose_apply, Matrix.of_apply]
  congr 1
  apply propext
  constructor <;> rintro rfl <;> simp

theorem swapM_inj : Function.Injective (swapM : Matrix (ι ⊕ ι) (ι ⊕ ι) F).mulVec := by
  intro v w h
  rw [swapM_mulVec, swapM_mulVec] at h
  funext s
  simpa using congrFun h s.swap

theorem fromBlocks_pow (A B : Matrix ι ι F) (k : ℕ) :
    (Matrix.fromBlocks A 0 0 B) ^ k = Matrix.fromBlocks (A ^ k) 0 0 (B ^ k) := by
  induction k with
  | zero => simp [Matrix.fromBlocks_one]
  | succ k ih => rw [pow_succ, ih, Matrix.fromBlocks_multiply]; simp [pow_succ]

theorem dbl_pair (b c : V →ₗ[F] (ι → F)) (D : Matrix ι ι F) (i j : ℕ) (y y' : V) :
    ((Matrix.fromBlocks Dᵀ 0 0 D) ^ i *ᵥ dbl b c y) ⬝ᵥ
        (swapM *ᵥ ((Matrix.fromBlocks Dᵀ 0 0 D) ^ j *ᵥ dbl b c y'))
      = tri (b y) (D ^ (i + j)) (c y') + tri (b y') (D ^ (i + j)) (c y) := by
  rw [fromBlocks_pow, fromBlocks_pow, dbl_apply, dbl_apply, Matrix.fromBlocks_mulVec,
    Matrix.fromBlocks_mulVec, swapM_mulVec]
  have e : ∀ u v : ι ⊕ ι → F, u ⬝ᵥ (fun s => v s.swap)
      = (u ∘ Sum.inl) ⬝ᵥ (v ∘ Sum.inr) + (u ∘ Sum.inr) ⬝ᵥ (v ∘ Sum.inl) := by
    intro u v
    simp [dotProduct, Fintype.sum_sum_type]
  rw [e]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, zero_mulVec, add_zero, zero_add]
  have h1 : (Dᵀ ^ i *ᵥ b y) ⬝ᵥ (D ^ j *ᵥ c y') = tri (b y) (D ^ (i + j)) (c y') := by
    rw [← Matrix.transpose_pow, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← pow_add,
      tri]
  have h2 : (D ^ i *ᵥ c y) ⬝ᵥ (Dᵀ ^ j *ᵥ b y') = tri (b y') (D ^ (i + j)) (c y) := by
    rw [dotProduct_comm, ← Matrix.transpose_pow, mulVec_transpose, ← dotProduct_mulVec,
      mulVec_mulVec, ← pow_add, add_comm, tri]
  convert congrArg₂ (· + ·) h1 h2 using 2

end Double

section General

variable {F : Type*} [Field F] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem card_chain [Infinite F] (h2 : (2 : F) ≠ 0) (hn : 3 ≤ n)
    (S : SchurDataV (pfOn univ : (Edge (2 * n) → F) → F) n ι) (B₁ B₂ : ℕ)
    (hB₁ : ∀ T : Finset (Edge (2 * n)), ¬ HasMatching T (n - 1) → T.card ≤ B₁)
    (hB₂ : ∀ T : Finset (Edge (2 * n)), ¬ HasMatching T (n - 2) → T.card ≤ B₂) :
    Fintype.card (Edge (2 * n)) + min (3 * (n - 3)) (B₁ - B₂) ≤ B₁ + Fintype.card ι := by
  obtain ⟨hK1, -⟩ := card_ge_aux hn S B₁ hB₁
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 3 := ⟨n - 3, by omega⟩
  have htop : ∀ y, tri (S.b y) (S.D y ^ (r + 1)) (S.c y) = pfOn univ y := fun y => S.htop y
  set K : Submodule F (Edge (2 * (r + 3)) → F) := LinearMap.ker S.b ⊓ LinearMap.ker S.c with hK
  have hKb : ∀ z ∈ K, S.b z = 0 := fun z hz => LinearMap.mem_ker.mp hz.1
  have hKc : ∀ z ∈ K, S.c z = 0 := fun z hz => LinearMap.mem_ker.mp hz.2
  have hlow0 : ∀ z ∈ K, ∀ k, k ≤ r → ∀ y y' : Edge (2 * (r + 3)) → F,
      tri (S.b y) (S.D z ^ k) (S.c y') + tri (S.b y') (S.D z ^ k) (S.c y) = 0 :=
    fun z hz k hk y y' => pol_gen S.b S.c S.D (hKb z hz) (hKc z hz) (r := r)
      (fun k hk y => S.hlow k (by omega) y) k hk y y'
  have hrn := LinearMap.finrank_range_add_finrank_ker (dbl S.b S.c)
  rw [ker_dbl, ← hK, Module.finrank_fintype_fun_eq_card] at hrn
  have hcard : Fintype.card (ι ⊕ ι) = 2 * Fintype.card ι := by
    rw [Fintype.card_sum]; ring
  have hiso := chain_bound h2 swapM swapM_transpose swapM_inj (dbl S.b S.c)
    (Matrix.fromBlocks (S.D 0)ᵀ 0 0 (S.D 0))
    (fun k y y' => tri (S.b y) (S.D 0 ^ k) (S.c y') + tri (S.b y') (S.D 0 ^ k) (S.c y))
    (fun i j y y' => dbl_pair S.b S.c (S.D 0) i j y y') 0
    (fun k hk y y' => hlow0 0 (Submodule.zero_mem _) k (by omega) y y')
    (R := Fin 0) (fun i => i.elim0) (by simp)
  simp only [Fintype.card_fin, zero_mul, add_zero, hcard] at hiso
  by_cases hA : HasMatching (Gen.pivots wS K) (r + 3 - 2)
  · obtain ⟨e, z, hz, hdet⟩ := exists_hess (F := F) (by omega) K hA
    have hG : (Matrix.of fun i k =>
        tri (S.b (Pi.single (e i) 1)) (S.D z ^ (r + 1)) (S.c (Pi.single (e k) 1))
          + tri (S.b (Pi.single (e k) 1)) (S.D z ^ (r + 1)) (S.c (Pi.single (e i) 1))).det ≠ 0 := by
      convert hdet using 3
      funext i k
      rw [hpf_eq S.b S.c S.D (hKb z hz) (hKc z hz) htop]
    have hch := chain_bound h2 swapM swapM_transpose swapM_inj (dbl S.b S.c)
      (Matrix.fromBlocks (S.D z)ᵀ 0 0 (S.D z))
      (fun k y y' => tri (S.b y) (S.D z ^ k) (S.c y') + tri (S.b y') (S.D z ^ k) (S.c y))
      (fun i j y y' => dbl_pair S.b S.c (S.D z) i j y y') r
      (fun k hk y y' => hlow0 z hz k hk y y') (fun i => Pi.single (e i) 1) hG
    rw [card_edge4, hcard] at hch
    have : min (3 * (r + 3 - 3)) (B₁ - B₂) ≤ 3 * r := (min_le_left _ _).trans (by omega)
    omega
  · have hK2 : finrank F K ≤ B₂ := (Gen.finrank_le_card_pivots wS K).trans (hB₂ _ hA)
    have : min (3 * (r + 3 - 3)) (B₁ - B₂) ≤ B₁ - B₂ := min_le_right _ _
    omega

end General

/-! ### Main theorems -/

section Main

variable {F : Type*} [Field F] {n k : ℕ}

/-- **The Krylov chain bound for the determinantal complexity of `pf_{2n}`.** -/
theorem dc_pf_chain [Infinite F] (h2 : (2 : F) ≠ 0) (hn : 3 ≤ n) (B₁ B₂ : ℕ)
    (hB₁ : ∀ T : Finset (Edge (2 * n)), ¬ HasMatching T (n - 1) → T.card ≤ B₁)
    (hB₂ : ∀ T : Finset (Edge (2 * n)), ¬ HasMatching T (n - 2) → T.card ≤ B₂)
    (A₀ : Matrix (Fin k) (Fin k) F) (A₁ : (Edge (2 * n) → F) →ₗ[F] Matrix (Fin k) (Fin k) F)
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) :
    Fintype.card (Edge (2 * n)) + min (3 * (n - 3)) (B₁ - B₂) + 1 ≤ B₁ + k := by
  obtain ⟨ι, _, _, hcard, ⟨S⟩⟩ :=
    schur_normal_form_hom (V := Edge (2 * n) → F) (d := n) (by omega)
      (pfOn univ : (Edge (2 * n) → F) → F) (pf_smul n) A₀ A₁ hdet
      (regular_of_rep (by omega) A₀ A₁ hdet)
  have := card_chain h2 hn S B₁ B₂ hB₁ hB₂
  omega

/-- **The Krylov chain bound for the symmetric determinantal complexity of `pf_{2n}`.** -/
theorem sdc_pf_chain [Infinite F] (h2 : (2 : F) ≠ 0) (hn : 3 ≤ n) (B₁ B₂ : ℕ)
    (hB₁ : ∀ T : Finset (Edge (2 * n)), ¬ HasMatching T (n - 1) → T.card ≤ B₁)
    (hB₂ : ∀ T : Finset (Edge (2 * n)), ¬ HasMatching T (n - 2) → T.card ≤ B₂)
    (A₀ : Matrix (Fin k) (Fin k) F) (A₁ : (Edge (2 * n) → F) →ₗ[F] Matrix (Fin k) (Fin k) F)
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ x, (A₁ x)ᵀ = A₁ x)
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) :
    2 * Fintype.card (Edge (2 * n)) + 2 * min (3 * (n - 3)) (B₁ - B₂) + 1 ≤ 2 * B₁ + k := by
  obtain ⟨ι, _, _, hcard, S, M, hM, hinj, hcM, hDM⟩ :=
    symm_schur_normal_form (V := Edge (2 * n) → F) (d := n) h2 (by omega)
      (pfOn univ : (Edge (2 * n) → F) → F) (pf_smul n) A₀ A₁ hsym₀ hsym₁ hdet
      (regular_of_symm_rep h2 (by omega) A₀ A₁ hsym₀ hsym₁ hdet)
  have := card_chain_symm h2 hn S M hM hinj hcM hDM B₁ B₂ hB₁ hB₂
  omega

end Main

/-! ### All orders `2 n ≥ 24` -/

section Large

variable {F : Type*} [Field F] {n k : ℕ}

/-- **Erdős–Gallai for matchings of size `n - 2`, `n ≥ 12`.** A graph on `2 n` vertices without
a matching of size `n - 2` has at most `C(2 n - 5, 2)` edges. -/
theorem eg_gen2 (hn : 12 ≤ n) (T : Finset (Edge (2 * n)))
    (h : ¬ HasMatching T (n - 2)) : T.card ≤ (2 * n - 5).choose 2 := by
  classical
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 3 := ⟨n - 3, by omega⟩
  have h' : ¬ HasMatching T (t + 1) := by
    have e : t + 3 - 2 = t + 1 := by omega
    rwa [e] at h
  refine eg_bound T t (by omega) h' _ fun a => ?_
  have ha := a.isLt
  set L := 2 * t + 1 - a.val with hL
  have hsub : (univ.filter fun e : Edge (2 * (t + 3)) =>
      e.1.1.val < a.val ∨ e.1.2.val < 2 * t + 1 - a.val)
      ⊆ (univ.filter fun e : Edge (2 * (t + 3)) => e.1.2.val < L) ∪
        (univ.filter fun e : Edge (2 * (t + 3)) => e.1.1.val < a.val ∧ L ≤ e.1.2.val) := by
    intro e he
    rw [Finset.mem_filter] at he
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h2 : e.1.2.val < L
    · exact Or.inl ⟨Finset.mem_univ _, h2⟩
    · refine Or.inr ⟨Finset.mem_univ _, ?_, by omega⟩
      rcases he.2 with h1 | h1
      · exact h1
      · exact absurd h1 (by omega)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  refine (Nat.add_le_add (card_below_le L (by omega)) (card_cross_le a.val L)).trans ?_
  have hLa : L + a.val = 2 * (t + 3) - 5 := by omega
  have e1 := two_mul_choose_two L
  have e2 := two_mul_choose_two (2 * (t + 3) - 5)
  rw [← hLa] at e2 ⊢
  have hm : 2 * (t + 3) - L = 5 + a.val := by omega
  rw [hm]
  have hL1 : 1 ≤ L := by omega
  have hbig : a.val * (11 + a.val) ≤ 2 * L * a.val := by
    have : 11 + a.val ≤ 2 * L := by omega
    nlinarith
  clear_value L
  clear hsub hL hm hLa
  generalize a.val = b at *
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  rw [Nat.add_sub_cancel] at e1
  rw [show L' + 1 + b - 1 = L' + b by omega] at e2
  nlinarith

theorem choose_diff (hn : 3 ≤ n) : (2 * n - 3).choose 2 = (2 * n - 5).choose 2 + (4 * n - 9) := by
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 3 := ⟨n - 3, by omega⟩
  rw [show 2 * (s + 3) - 3 = 2 * s + 3 by omega, show 2 * (s + 3) - 5 = 2 * s + 1 by omega,
    show 4 * (s + 3) - 9 = 4 * s + 3 by omega]
  have e1 := two_mul_choose_two (2 * s + 3)
  have e2 := two_mul_choose_two (2 * s + 1)
  rw [show 2 * s + 3 - 1 = 2 * s + 2 by omega] at e1
  rw [show 2 * s + 1 - 1 = 2 * s by omega] at e2
  nlinarith

theorem min_large (hn : 12 ≤ n) :
    min (3 * (n - 3)) ((2 * n - 3).choose 2 - (2 * n - 5).choose 2) = 3 * (n - 3) := by
  rw [choose_diff (by omega)]
  apply min_eq_left
  omega

/-- **`dc(pf_{2n}) ≥ 9 n - 14`** for `n ≥ 12`, over every infinite field with `2 ≠ 0`. -/
theorem dc_pf_large [Infinite F] (h2 : (2 : F) ≠ 0) (hn : 12 ≤ n)
    {A₀ : Matrix (Fin k) (Fin k) F} {A₁ : (Edge (2 * n) → F) →ₗ[F] Matrix (Fin k) (Fin k) F}
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) : 9 * n - 14 ≤ k := by
  have := dc_pf_chain h2 (by omega) _ _ (eg_gen (by omega)) (eg_gen2 hn) A₀ A₁ hdet
  rw [min_large hn, card_diff (by omega)] at this
  omega

/-- **`sdc(pf_{2n}) ≥ 18 n - 29`** for `n ≥ 12`, over every infinite field with `2 ≠ 0`. -/
theorem sdc_pf_large [Infinite F] (h2 : (2 : F) ≠ 0) (hn : 12 ≤ n)
    {A₀ : Matrix (Fin k) (Fin k) F} {A₁ : (Edge (2 * n) → F) →ₗ[F] Matrix (Fin k) (Fin k) F}
    (hsym₀ : A₀ᵀ = A₀) (hsym₁ : ∀ x, (A₁ x)ᵀ = A₁ x)
    (hdet : ∀ x, (A₀ + A₁ x).det = pfOn univ x) : 18 * n - 29 ≤ k := by
  have := sdc_pf_chain h2 (by omega) _ _ (eg_gen (by omega)) (eg_gen2 hn) A₀ A₁ hsym₀ hsym₁ hdet
  rw [min_large hn, card_diff (by omega)] at this
  omega

end Large

end Pfaffian
