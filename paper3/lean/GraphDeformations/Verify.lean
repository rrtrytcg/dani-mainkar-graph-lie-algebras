import GraphDeformations

/-!
# Zero-Axiom Verification Audit for `GraphDeformations`

Prints all axioms used by every top-level theorem in Paper 3's Lean 4.36.0 library.
Expected axioms: only Lean 4's standard foundational axioms (`propext`, `Classical.choice`,
`Quot.sound`) — ZERO `sorryAx`, ZERO custom axioms.
-/

-- Combinatorial Complement Duality, Graded 2-Step Rigidity, & Disjunctive Vicinal Bounds
#print axioms GraphDeformations.SimpleGraph.vicinalLe_compl_iff
#print axioms GraphDeformations.SimpleGraph.edgeCount_compl_add
#print axioms GraphDeformations.SimpleGraph.vicinalCount_compl
#print axioms GraphDeformations.SimpleGraph.weightZero_dim_compl
#print axioms GraphDeformations.SimpleGraph.graded_two_step_rigid_iff_of_ge_five
#print axioms GraphDeformations.SimpleGraph.two_mul_nonEdgeCount_le_disjVicinalCount
#print axioms GraphDeformations.SimpleGraph.disjVicinalCount_le_n_mul_nonEdgeCount
#print axioms GraphDeformations.SimpleGraph.disjVicinalCount_zero_iff_complete
#print axioms GraphDeformations.SimpleGraph.disjVicinalLe_all_iff_indepTriple_isolated
#print axioms GraphDeformations.SimpleGraph.isDisjVicinalAntichain_of_girth5_minDeg3
#print axioms GraphDeformations.SimpleGraph.disjVicinalCount_eq_two_mul_of_antichain

-- Lie Algebra, Derivation Complement Duality, & Grassmannian Self-Duality of H^2_{CE,0}
#print axioms GraphDeformations.bracket_self
#print axioms GraphDeformations.bracket_antisymm
#print axioms GraphDeformations.bracket_jacobi
#print axioms GraphDeformations.inVicinalInc_compl_negTranspose_iff
#print axioms GraphDeformations.negTranspose_matComm
#print axioms GraphDeformations.d1CE_weightZero_nonEdge
#print axioms GraphDeformations.d1CE_weightZero_edge_of_B
#print axioms GraphDeformations.complTranspose_orbitTangent
#print axioms GraphDeformations.complTranspose_inOrbitTangent_iff
#print axioms GraphDeformations.orbitTangent_eq_zero_of_inVicinalInc

-- Weight -1 Complete Characteristic-Free Classification
#print axioms GraphDeformations.d1NegOne_injective
#print axioms GraphDeformations.gaugeShiftAlpha_vanishes_on_edges
#print axioms GraphDeformations.d2CE_weightNegOne_vBasis
#print axioms GraphDeformations.weightNegOne_alpha_in_disjVicinalInc
#print axioms GraphDeformations.weightNegOne_pureBeta_iff
#print axioms GraphDeformations.liftNegOne_isCocycle

-- Exact Linear Integrability & Constructive Non-Rigidity
#print axioms GraphDeformations.weightZero_exact_deformation
#print axioms GraphDeformations.pureBeta_commuting_exact_deformation
#print axioms GraphDeformations.explicit_non_nilpotent_deformation

-- Weight -2 Decomposition & Modular Anomalies (char 2 & char 3)
#print axioms GraphDeformations.weightNegTwo_isolated_block_decouples
#print axioms GraphDeformations.weightNegTwo_component_block_diagonal
#print axioms GraphDeformations.complete_symForm_weightNegTwo_isCocycle
#print axioms GraphDeformations.charThree_triangle_weightNegTwo_isCocycle
#print axioms GraphDeformations.charTwo_leaf_weightNegTwo_isCocycle

-- Module 6: WeightNegTwoComplete (Complete-Graph Exhaustion, K4 char-3 10-dim, Generalized char-2 Leaf-Cherry)
#print axioms GraphDeformations.complete_weightNegTwo_exhaustion_charNeThree
#print axioms GraphDeformations.complete_weightNegTwo_exhaustion_of_ge_five
#print axioms GraphDeformations.charThree_K4_sym4Form_weightNegTwo_isCocycle
#print axioms GraphDeformations.charTwo_genLeafCherry_weightNegTwo_isCocycle
