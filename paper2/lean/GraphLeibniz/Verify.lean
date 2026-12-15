import GraphLeibniz

/-!
# Verification Audit (`#print axioms`)

Run via:
```
lake clean && lake build && lake env lean GraphLeibniz/Verify.lean
```
Confirms that all 31 core theorems in `GraphLeibniz` compile cleanly with zero
`sorryAx` and zero custom axioms (depending only on standard Lean axioms
`propext`, `Classical.choice`, and `Quot.sound`).
-/

open GraphLeibniz

-- 1. Graph foundations & Lie algebra structure (`Basic`, `LieAlgebra`)
#print axioms SimpleGraph.girth_ge_five_vicinal_antichain
#print axioms SimpleGraph.minDegAtLeastTwo_of_vicinalAntichain
#print axioms SimpleGraph.hasNoIsolatedEdge_of_vicinalAntichain
#print axioms SimpleGraph.girth_ge_five_minDeg3_disjVicinal_iff
#print axioms GraphLieAlg.bracket_jacobi
#print axioms GraphLieAlg.isCentral_iff

-- 2. Invariant symmetric bilinear forms & Cartan–Koszul map (`InvariantForms`, char ≠ 2)
#print axioms mkInvariantSymForm_isInvariant
#print axioms eq_mkInvariantSymForm
#print axioms isTriangleFree_iff_cartanKoszul_zero

-- 3. Pirashvili relative cohomology & universal splitting (`LeibnizCohomology`, char ≠ 2)
#print axioms isPirashviliRel0_iff_central_inv
#print axioms isSymLeibniz2Cocycle_iff
#print axioms universal_pirashvili_splitting
#print axioms triangleFree_iff_no_coupled_leibniz
#print axioms universal_pirashvili_splitting_trivial

-- 4. Full equivariant symmetric tower & connectivity (`EquivariantSym`, char ≠ 2)
#print axioms mkKappa_isEquivariantSym
#print axioms equivariantSym_decomp
#print axioms isConnected_iff_standard_equivariantSym

-- 5. Characteristic-free graded adjoint cohomology `H^2_{CE, w}` (`GradedDeformations`, `WeightNegOne`, arbitrary char)
#print axioms weightZero_every_cochain_is_cocycle
#print axioms weightZero_coboundary_ker_iff_der0
#print axioms weightNegThree_vanishing
#print axioms weightNegTwo_inVicinalInc
#print axioms weightNegTwo_edge_edge_eq
#print axioms weightNegTwo_vanishing_of_antichain
#print axioms girth_ge_five_weightNegTwo_vanishing
#print axioms d1NegOne_injective
#print axioms gaugeShiftAlpha_vanishes_on_edges
#print axioms weightNegOne_gauge_shift_eq
#print axioms weightNegOne_isLie2Cocycle_iff
#print axioms weightNegOne_alpha_in_disjVicinalInc
#print axioms weightNegOne_pureBeta_iff
#print axioms liftNegOne_isLie2Cocycle
