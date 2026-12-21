import GraphDeform.Regimes
import GraphDeform.Witnesses

/-!
# Axiom Audit for `GraphDeform` (Paper 6)

Prints axioms for every headline theorem and bridge declaration to verify strict
adherence to the 3-axiom allowlist `[propext, Classical.choice, Quot.sound]`,
zero Mathlib dependencies, zero compiler warnings.
-/

-- Contravariant Textbook Bridge + Asymmetric Non-Vacuity Witness
#print axioms GraphDeform.GraphLieElem.graphLie_isTextbookLie
#print axioms GraphDeform.deformedBracket_jacobi_iff
#print axioms GraphDeform.deformed_isTextbookLie
#print axioms GraphDeform.pawHub_nonvacuous

-- Theorem 1 Universal All-n Structural Backbone
#print axioms GraphDeform.step1_vRep_reduction
#print axioms GraphDeform.vicinal_support
#print axioms GraphDeform.support_localization_triangleFree
#print axioms GraphDeform.support_localization_charNeThree
#print axioms GraphDeform.identity_I1_endpoint_diag
#print axioms GraphDeform.sigma_symm
#print axioms GraphDeform.identity_I2_nonadj_off_edge
#print axioms GraphDeform.identity_I3_adj_off_edge
#print axioms GraphDeform.identity_I4_disjoint_edge
#print axioms GraphDeform.identity_I5_asym_nbhd
#print axioms GraphDeform.identity_I5_charTwo_closed_twins
#print axioms GraphDeform.identity_I6a_rho_vanish
#print axioms GraphDeform.identity_I6b_triangle_diag
#print axioms GraphDeform.identity_I6b_triangle_diag_zero
#print axioms GraphDeform.identity_I6c_rho_triangle_eq
#print axioms GraphDeform.disjoint_local_hubs

-- Theorem 1 Step 4/5 Char-2 Disjointness & Explicit Regime Lie Algebras (All n)
#print axioms GraphDeform.local_hub_f2_block_disjoint
#print axioms GraphDeform.bipartite_block_disjointness
#print axioms GraphDeform.bilsymCochain_isCocycle
#print axioms GraphDeform.bilsymCochain_sqZero
#print axioms GraphDeform.bilsymCochain_textbookLie
#print axioms GraphDeform.bipartiteCoreCochain_isCocycle
#print axioms GraphDeform.bipartiteCoreCochain_sqZero
#print axioms GraphDeform.bipartiteCoreCochain_textbookLie
#print axioms GraphDeform.houseBridgeCochain_isCocycle
#print axioms GraphDeform.houseBridgeCochain_sqZero
#print axioms GraphDeform.houseBridgeCochain_textbookLie

-- Theorem 3 Unconditional All-n Weight-(-1) Primary Dichotomy
#print axioms GraphDeform.thm3_K2_unobstructed
#print axioms GraphDeform.thm3_P3_obstructed
#print axioms GraphDeform.thm3_caseA_disjoint_edges
#print axioms GraphDeform.thm3_caseB_star
#print axioms GraphDeform.thm3_all_n_ge_four

-- Exact Kernel-Checked Modular & Massey Witnesses
#print axioms GraphDeform.p4JumpF2_isCocycle
#print axioms GraphDeform.p4JumpF2_sqZero
#print axioms GraphDeform.p4JumpF2_textbookLie
#print axioms GraphDeform.p4Char0Obs_obstructed_not_two
#print axioms GraphDeform.k3JumpCombo_isCocycle
#print axioms GraphDeform.k3JumpCombo_quadric_iff
#print axioms GraphDeform.k3Jump0_textbookLie
#print axioms GraphDeform.k3Jump0_perfect
#print axioms GraphDeform.k3Jump0_levi_split
#print axioms GraphDeform.k3Phi1_isCocycle
#print axioms GraphDeform.k3Phi1_torsion_lift
#print axioms GraphDeform.k3Phi1_obstructed_charThree
#print axioms GraphDeform.k3Phi1_massey_obstructed
#print axioms GraphDeform.k3WittF5_textbookLie
#print axioms GraphDeform.k3WittF5_is_witt_direct_sum
#print axioms GraphDeform.g5JumpF3_isCocycle
#print axioms GraphDeform.g5JumpF3_sqZero
#print axioms GraphDeform.g5JumpF3_textbookLie
#print axioms GraphDeform.g5JumpF3_perfect
#print axioms GraphDeform.ehMgJumpF2_isCocycle
#print axioms GraphDeform.ehMgJumpF2_sqZero
#print axioms GraphDeform.ehMgJumpF2_textbookLie
