import BealWave14A

/-!
# TCB Axiom Audit (`BealWave14A.VerifyAll`)

Prints the exact axiom footprint of every exported Wave 14A theorem.
Every output must be strictly a subset of `{propext, Classical.choice, Quot.sound}`.
-/

-- Carry-Interpolation Core & Basepoint-Freeness
#print axioms BealWave14A.CarryInterpolation.cauchy_beta_sum_eq
#print axioms BealWave14A.CarryInterpolation.carryBasisPoly_monic
#print axioms BealWave14A.CarryInterpolation.carryBasisPoly_natDegree
#print axioms BealWave14A.CarryInterpolation.carryBasisPoly_sum_eq_zero
#print axioms BealWave14A.CarryInterpolation.carryBasisEvalMatrix_det_ne_zero
#print axioms BealWave14A.CarryInterpolation.cauchyBetaMatrix_det_ne_zero
#print axioms BealWave14A.CarryInterpolation.carryCongruenceMap_surjective_and_finrank
#print axioms BealWave14A.CarryInterpolation.carry_interpolation_eval_surjective
#print axioms BealWave14A.CarryInterpolation.carry_interpolation_basepoint_free
#print axioms BealWave14A.CarryInterpolation.carry_contact_inequality

-- Tower Collapse & Weighted Encoding
#print axioms BealWave14A.TowerCollapse.log_bound_implies_lt_tow2
#print axioms BealWave14A.TowerCollapse.exp_1001_lt_tow1_1445
#print axioms BealWave14A.TowerCollapse.beal_tower_collapse_all_regimes
#print axioms BealWave14A.TowerCollapse.large_exp_weight_bounds
#print axioms BealWave14A.TowerCollapse.target_net_savings_positive
#print axioms BealWave14A.TowerCollapse.simulation_window_lower_bound
#print axioms BealWave14A.TowerCollapse.single_target_acth_countermodel

-- Pasten Zero-Tower & ERH-Repaired JNT 2024
#print axioms BealWave14A.PastenNonIterative.pasten_sigma_gt_half
#print axioms BealWave14A.PastenNonIterative.pasten_master_arithmetic_slack
#print axioms BealWave14A.PastenNonIterative.pasten_zero_tower_master_bound
#print axioms BealWave14A.PastenNonIterative.pasten_two_base_unknown_C_zero_tower
#print axioms BealWave14A.PastenNonIterative.bugeaud_laurent_self_inversion
#print axioms BealWave14A.PastenNonIterative.erh_jnt_exponent_lock_two_thirds
#print axioms BealWave14A.PastenNonIterative.erh_jnt_effective_divisor_bound
#print axioms BealWave14A.PastenNonIterative.a5_char_p_rank_drop

-- 4D CM Jacobian Kummer Quotient
#print axioms BealWave14A.CMKummerQuotient.cm_local_depth_floor_eq_p_ge_7
#print axioms BealWave14A.CMKummerQuotient.cm_global_log_M_exact_identity
#print axioms BealWave14A.CMKummerQuotient.central_neg_id_H1_vanishing
#print axioms BealWave14A.CMKummerQuotient.cm_frobenius_disc5_gcd_cert
#print axioms BealWave14A.CMKummerQuotient.cm_frobenius_prime_not_dvd_both
#print axioms BealWave14A.CMKummerQuotient.cm_p11_fifth_powers_and_nonsquare
#print axioms BealWave14A.CMKummerQuotient.cm_jacobian_4d_kummer_assembly

-- Flagship Headline Main Assembly
#print axioms BealWave14A.main_carry_interpolation_basepoint_free
#print axioms BealWave14A.main_beal_tower_collapse
#print axioms BealWave14A.main_pasten_zero_tower_two_base
#print axioms BealWave14A.main_erh_repaired_jnt_and_exponent_lock
#print axioms BealWave14A.main_cm_jacobian_4d_kummer_quotient
