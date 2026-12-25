# Theorem M for gates reading t linear forms (Lean 4)

`MultiForm.lean` extends Theorem M (Theorem 3.3) of arXiv:2612.00720v7 (T. S. Tomar) from bottom
gates `G(⟨u,x⟩, y)` to gates `G(⟨u₁,x⟩, …, ⟨u_t,x⟩, y)`: `M_multi_holds : M_multi`.
It is a new file on top of the paper's ancillary Lean development (`lean.tar.gz`, Lean v4.35.0,
Mathlib v4.35.0) and reuses its one-sided lemma `osl_holds` unchanged; only Lemma 3.10 and
Corollary 3.11 are re-proved (`young_struct_m`, `cover_m`), and the reduction `M_thm_of_osl` is
repeated with `c = (2w+1)^(D·t)`.

Check (2026-12-25): unpack the paper's `lean.tar.gz`, put this file at
`EpRigidity/Ext/MultiForm.lean`, run `lake exe cache get`, `lake build EpRigidity.Proofs.M.OSL`,
then `lake env lean EpRigidity/Ext/MultiForm.lean`.
Result: no errors; `#print axioms EpRigidity.ThmM.M_multi_holds` gives
`[propext, Classical.choice, Quot.sound]`. Lean kernel only; the other kernels were not run.

Note: this is a special case of Corollary 3.34(1) of the paper (gates with few distinct x-weights,
formalized there as `Mw_cor_distinct_holds`), via the base-(2wk+1) encoding
u = Σ_l (2wk+1)^l u_l, which takes ≤ (2w+1)^t values. Not a new result.
