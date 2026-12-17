import GraphIntegralForms

/-!
# Zero-Axiom Verification Audit for `GraphIntegralForms` (Paper 4)

Prints all axioms used by every top-level theorem in Paper 4's Lean 4.36.0 library.
Expected axioms: only Lean 4's standard foundational axioms (`propext`, `Classical.choice`,
`Quot.sound`) — ZERO `sorryAx`, ZERO custom axioms.
-/

-- Module 1: Basic (Concise-Dimension Rigidity, Integral Twists, Invertibility Radical)
#print axioms GraphIntegralForms.integral_twist_mode1_rightInv
#print axioms GraphIntegralForms.concise_rigidity_mode1
#print axioms GraphIntegralForms.concise_rigidity_mode3
#print axioms GraphIntegralForms.invRadicalSubspace
#print axioms GraphIntegralForms.sliceSpaceEquiv_radical_iff
#print axioms GraphIntegralForms.not_sliceSpaceEquiv_of_radical_zero_vs_nonzero

-- Module 2: Witness 1 (2x2x2 Canceling-Denominator Warm-Up)
#print axioms GraphIntegralForms.witness1_rational_equiv
#print axioms GraphIntegralForms.witness1_snf_trivial_T1
#print axioms GraphIntegralForms.witness1_snf_trivial_T2
#print axioms GraphIntegralForms.witness1_mod2_W

-- Module 3: GraphLattices (Universal SNF Triviality, Integral Complement Duality, Threshold Rigidity)
#print axioms GraphIntegralForms.SimpleGraph.dm_F3_hasRightInverse
#print axioms GraphIntegralForms.SimpleGraph.dm_F1_hasRightInverse
#print axioms GraphIntegralForms.SimpleGraph.dm_F2_hasRightInverse
#print axioms GraphIntegralForms.SimpleGraph.graphLattice_ann_eq_compl
#print axioms GraphIntegralForms.SimpleGraph.glzEquiv_ann
#print axioms GraphIntegralForms.SimpleGraph.glqEquiv_ann
#print axioms GraphIntegralForms.SimpleGraph.flattening_rigid_compl_iff
#print axioms GraphIntegralForms.SimpleGraph.exists_glz_last_col_scaled
#print axioms GraphIntegralForms.SimpleGraph.flattening_rigid_addIsolated
#print axioms GraphIntegralForms.SimpleGraph.threshold_flattening_rigid

-- Module 4: MinimalAntichains (Unified L_G(d) for {2K_2, P_4, C_4} & All-N Separation)
#print axioms GraphIntegralForms.P_d_det
#print axioms GraphIntegralForms.Q_2K2_det
#print axioms GraphIntegralForms.Q_P4_det
#print axioms GraphIntegralForms.Q_C4_det
#print axioms GraphIntegralForms.bracket_compat_A2
#print axioms GraphIntegralForms.bracket_compat_B2
#print axioms GraphIntegralForms.bracket_compat_C2
#print axioms GraphIntegralForms.bracket_compat_D2
#print axioms GraphIntegralForms.L_2K2_snf_trivial
#print axioms GraphIntegralForms.L_P4_snf_trivial
#print axioms GraphIntegralForms.L_C4_snf_trivial
#print axioms GraphIntegralForms.Md_quadratic
#print axioms GraphIntegralForms.lowerTri_isInv_iff
#print axioms GraphIntegralForms.twoK2_not_equiv_all_N
#print axioms GraphIntegralForms.P4_not_equiv_all_N
#print axioms GraphIntegralForms.gl2_span_M2
#print axioms GraphIntegralForms.pureGL2_invariant_ideal_zero

-- Module 5: DirectSumLift (H ⊔ 2K_2 Strict Inequality & Explicit C_5 Family)
#print axioms GraphIntegralForms.direct_sum_lift_strict_ineq
#print axioms GraphIntegralForms.L_C5_bracket_compat
#print axioms GraphIntegralForms.L_C5_snf_trivial
