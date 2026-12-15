import Perm5
import Perm6
import Perm7
import Chow
import Hafnian

/-! Axiom audit: every main result may depend only on Lean's three standard axioms
`propext`, `Classical.choice`, `Quot.sound`. -/

#print axioms Perm5.rdc_perm5_ge_20
#print axioms Perm5.rdc_perm5_ge_20'
#print axioms Perm5.rdc_perm5_ge_20_scaled
#print axioms Perm5.rdc_perm5_complex
#print axioms Perm5.rdc_perm5_ge_18
#print axioms Perm5.rdc_perm5_ge_17
#print axioms Perm6.rdc_perm6_ge_23
#print axioms Perm6.rdc_perm6_ge_23'
#print axioms Perm6.rdc_perm6_ge_23_scaled
#print axioms Perm6.rdc_perm6_complex
#print axioms Perm6.rdc_perm6_ge_21
#print axioms PermN.schur_normal_form
#print axioms PermN.krylov_bound
#print axioms PermN.krylov_bound_6
#print axioms PermN.pointwise_cubic_5
#print axioms PermN.pointwise_cubic_6
#print axioms PermN.limit_kernel
#print axioms PermN.torus
#print axioms PermN.torus_codim
#print axioms PermN.exists_codim_map
#print axioms PermN.no_codim2_perm3
#print axioms PermN.no_codim3_T34
#print axioms PermN.no_hyperplane_D3
#print axioms PermN.emb_diag
#print axioms PermN.hyperbolic_pair
#print axioms PermN.torus_hyperplane
#print axioms Perm7.rdc_perm7_ge_26
#print axioms Perm7.rdc_perm7_ge_26'
#print axioms Perm7.rdc_perm7_ge_26_scaled
#print axioms Perm7.rdc_perm7_complex
#print axioms PermN.krylov_bound_7
#print axioms PermN.pointwise_cubic_gen
#print axioms PermN.hess_eq_gen
#print axioms PermN.ABP.exists_regular_det
#print axioms Perm5.abp_perm5_ge_21
#print axioms Perm6.abp_perm6_ge_24
#print axioms Perm7.abp_perm7_ge_27
#print axioms PermN.schur_normal_form_hom
#print axioms Chow.finrank_le_of_cubic_zero
#print axioms Chow.rdc_chow5_ge
#print axioms Chow.rdc_chow5_ge_scaled
#print axioms Chow.rdc_chow5_le
#print axioms Chow.abp_chow5_ge
#print axioms PermN.sym_pair_bound
#print axioms PermN.symm_schur_normal_form
#print axioms Perm5.rsdc_perm5_ge_39
#print axioms Perm6.rsdc_perm6_ge_45
#print axioms Perm7.rsdc_perm7_ge_51
#print axioms Chow.rsdc_chow5_ge
#print axioms PermN.det_symOf
#print axioms PermN.ABP.exists_regular_symm_det
#print axioms Chow.rsdc_chow5_le
#print axioms PermN.Unres.corank_two
#print axioms PermN.Unres.corank_two_symm
#print axioms Chow.regular_of_rep
#print axioms Chow.regular_of_symm_rep
#print axioms Chow.dc_chow5_ge
#print axioms Chow.sdc_chow5_ge
#print axioms PermN.krylov_bound_4_B
#print axioms PermN.budget4_ord
#print axioms PermN.budget4_sym
#print axioms PermN.Gen.torus
#print axioms PermN.Gen.torus_codim
#print axioms Hafnian.coefH_matching
#print axioms Hafnian.card_ge_48_B
#print axioms Hafnian.rdc_haf14_ge_49_of
#print axioms Hafnian.abp_haf14_ge_50_of
#print axioms Hafnian.rsdc_haf14_ge_97_of
#print axioms Hafnian.hasMatching_sh
#print axioms Hafnian.eg_bound
#print axioms Hafnian.eg14
#print axioms Hafnian.rdc_haf14_ge_49
#print axioms Hafnian.rdc_haf14_ge_49_scaled
#print axioms Hafnian.abp_haf14_ge_50
#print axioms Hafnian.rsdc_haf14_ge_97
#print axioms Hafnian.gen_minor6
#print axioms Hafnian.gen_cubic
#print axioms Hafnian.rdc_haf8_ge_19
#print axioms Hafnian.rdc_haf8_ge_19_scaled
#print axioms Hafnian.abp_haf8_ge_20
#print axioms Hafnian.rsdc_haf8_ge_37
#print axioms Hafnian.rdc_haf10_ge_28
#print axioms Hafnian.rdc_haf10_ge_28_scaled
#print axioms Hafnian.abp_haf10_ge_29
#print axioms Hafnian.rsdc_haf10_ge_55
#print axioms Hafnian.rdc_haf12_ge_38
#print axioms Hafnian.rdc_haf12_ge_38_scaled
#print axioms Hafnian.abp_haf12_ge_39
#print axioms Hafnian.rsdc_haf12_ge_75
