import PirashviliSplit

/-!
# Verification Entrypoint & Axiom Audit for `PirashviliSplit` (Paper 7)

Prints axioms for every headline theorem, textbook bridge, and concrete witness
in `PirashviliSplit`. Must show ONLY `[propext, Classical.choice, Quot.sound]`
(or fewer) with zero `sorryAx` and zero `Lean.ofReduceBool` / `Lean.trustCompiler`.
-/

#print axioms PirashviliSplit.CommField.toRingInv60
#print axioms PirashviliSplit.TwoStepSplit.fromCentralProjection
#print axioms PirashviliSplit.dLeib3_eq_dCE3_of_isAlt3
#print axioms PirashviliSplit.GraphLieElem.isTextbookLie
#print axioms PirashviliSplit.Heisenberg.isTextbookLie

#print axioms PirashviliSplit.thm1_universal_degree_one_splitting
#print axioms PirashviliSplit.nonvacuity_P3_adjoint_Z7

#print axioms PirashviliSplit.thm2_cup_leibniz_anticomm
#print axioms PirashviliSplit.Heisenberg.thm2_heisenberg_nonexact
#print axioms PirashviliSplit.Heisenberg.heis_h3_Z2_nonexact
#print axioms PirashviliSplit.Heisenberg.heis_h5_Z3_nonexact
#print axioms PirashviliSplit.Heisenberg.heis_h9_Z5_nonexact

#print axioms PirashviliSplit.LinearTripleSystem.thm3_linear_hypergraph_char3
#print axioms PirashviliSplit.LinearTripleSystem.thm3_fano_char3
#print axioms PirashviliSplit.LinearTripleSystem.thm3_sts13_char3
#print axioms PirashviliSplit.F2Graph.thm3_f2_delta0_triv_edges
#print axioms PirashviliSplit.F2Graph.thm3_f2_delta1_triv_k2k1
#print axioms PirashviliSplit.PetersenFlow.petersen_flow_div_three
