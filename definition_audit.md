# Lean 4 to LaTeX Definition & Theorem Statement Audit (Carbon Pass)

This audit compares every core Lean 4.36.0 definition and every `#print axioms`-audited top-level theorem in **`GraphLie`** (Paper 1, 35 declarations), **`GraphLeibniz`** (Paper 2, 31 declarations), and **`GraphDeformations`** (Paper 3, 39 declarations) against the exact mathematical definitions and theorem statements in:

- **Paper 1:** [`paper1/paper/graph_lie_vicinal_preorder.tex`](paper1/paper/graph_lie_vicinal_preorder.tex) (`GraphLie`, [`paper1/lean/GraphLie/Verify.lean`](paper1/lean/GraphLie/Verify.lean))
- **Paper 2:** [`paper2/paper/graph_leibniz_cohomology.tex`](paper2/paper/graph_leibniz_cohomology.tex) (`GraphLeibniz`, [`paper2/lean/GraphLeibniz/Verify.lean`](paper2/lean/GraphLeibniz/Verify.lean))
- **Paper 3:** [`paper3/paper/graph_adjoint_deformations.tex`](paper3/paper/graph_adjoint_deformations.tex) (`GraphDeformations`, [`paper3/lean/GraphDeformations/Verify.lean`](paper3/lean/GraphDeformations/Verify.lean))

All 105 Lean theorem signatures below were extracted directly from the Lean 4.36.0 type-checker (`#check @...`) and verified against `lake clean && lake build` + `Verify.lean` (`propext`, `Classical.choice`, `Quot.sound` only; zero `sorryAx`, zero custom axioms).

---

## Executive Summary & Carbon-Pass Findings

| Audit Criterion | Result | Notes |
|---|---|---|
| **Edge orientation** | **EXACT MATCH** | All three libraries orient undirected edges via `Edge G := { p : Fin n × Fin n // p.1 < p.2 ∧ G.adj p.1 p.2 }`, matching Paper 1 Def. 2.1, Paper 2 Def. 2.1, and Paper 3 Def. 2.1 (`bracket`, `inducedEdgeMat`, `triCoeff`, `triangleLift`, `triangleLiftTriv`). |
| **Field characteristic (`CommField`, `FieldNotTwo`, `CharTwo`, `CharThree`)** | **EXACT MATCH** | Every theorem claimed over an arbitrary field $k$ (including $\mathrm{char}(k) \in \{2, 3\}$) uses `[CommField K]` in Lean; every theorem requiring $\mathrm{char}(k) \neq 2$ uses `[FieldNotTwo K]` (`1 + 1 ≠ 0`); Paper 3's modular anomalies use `[CharTwo K]` (`1 + 1 = 0`) and `[CharThree K]` (`1 + 1 + 1 = 0`). Characteristic-free alternating 2-cochains use strict alternation `φ(x, x) = 0`. |
| **Hidden extra hypotheses** | **NONE FOUND** | Zero audited theorems carry undisclosed hypotheses beyond the corresponding paper statements. |
| **Isolated vertices & vacuous edge cases ($n = 0, 1$, $E = \emptyset$)** | **VERIFIED (5 transparent remarks)** | See **Boundary & Scope Notes** below (all minor, non-bug precision notes; zero mathematical discrepancies). |

---

## 1. Core Structures (Shared Across `GraphLie`, `GraphLeibniz`, and `GraphDeformations`)

| Lean 4 Declaration | Module(s) | Lean 4 Definition | LaTeX Counterpart | Status |
|---|---|---|---|---|
| `CommField K` | `Basic.lean` (all 3) | Commutative field axioms (`one_ne_zero`, `mul_inv_cancel`), no assumption on $1+1$ or $1+1+1$ | Arbitrary field $k$ (including $\mathrm{char}(k) \in \{2, 3\}$) | **Exact match** |
| `FieldNotTwo K` | `Basic.lean` (Papers 1–2) | Extends `CommField K` with `two_ne_zero : (1 : K) + 1 ≠ 0` | Field $k$ with $\mathrm{char}(k) \neq 2$ | **Exact match** |
| `CharTwo K` / `CharThree K` | `GraphDeformations/Basic.lean` | Extends `CommField K` with `char_two : (1 : K) + 1 = 0` / `char_three : (1 : K) + 1 + 1 = 0` | Field $k$ with $\mathrm{char}(k) = 2$ / $\mathrm{char}(k) = 3$ (Paper 3 Sec. 6) | **Exact match** |
| `SimpleGraph n` | `Basic.lean` (both) | `adj : Fin n → Fin n → Prop`, `symm`, `loopless`, `decAdj : DecidableRel adj` | Finite simple undirected graph $G = (V, E)$ with $V = \{0, \dots, n-1\}$ | **Exact match** |
| `Edge G` | `LieAlgebra.lean` (both) | `{ p : Fin n × Fin n // p.1 < p.2 ∧ G.adj p.1 p.2 }` with `e.u := e.val.1`, `e.v := e.val.2` | Oriented edge set $`\vec{E} = \{(u,v) \in V^2 : u < v, \{u,v\} \in E\}`$ (Paper 1 Def. 2.1; Paper 2 Def. 2.1) | **Exact match** |
| `GraphLieAlg G K` | `LieAlgebra.lean` (both) | `vert : Fin n → K`, `edge : Edge G → K` | $`\mathfrak{n}_G = V_k \oplus E_k \cong k^V \oplus k^{\vec{E}}`$ | **Exact match** |
| `GraphLieAlg.bracket` | `LieAlgebra.lean` (both) | `⟨fun _ => 0, fun e => x.vert e.u * y.vert e.v - x.vert e.v * y.vert e.u⟩` | $`[x, y]_V = 0`$, $`[x, y]_{e_{uv}} = x_u y_v - x_v y_u`$ (Paper 1 Eq. (1); Paper 2 Def. 2.1) | **Exact match** |
| `GraphLieAlg.IsCentral` | `LieAlgebra.lean` (both) | `∀ y : GraphLieAlg G K, bracket x y = 0` | $`x \in \mathfrak{z}(\mathfrak{n}_G)`$ (Paper 1 Prop. 2.2; Paper 2 Sec. 2.1) | **Exact match** |
| `SimpleGraph.IsIsolated` | `Basic.lean` (both) | `∀ v, ¬ G.adj u v` | $`u \in V^{\mathrm{iso}}`$ / $`u \in I = \{u \in V : N_G(u) = \emptyset\}`$ | **Exact match** |
| `SimpleGraph.VicinalLe` | `Basic.lean` (both) | `∀ x : Fin n, G.adj w x → G.adj u x ∨ x = u` | $`w \preceq_G u \iff N_G(w) \subseteq N_G[u]`$ (Paper 1 Def. 2.3; Paper 2 Sec. 2.1) | **Exact match** |
| `SimpleGraph.IsTwin` / `IsVicinalAntichain` / `IsVicinalTotal` | `Basic.lean` | `VicinalLe w u ∧ VicinalLe u w`; `∀ w u, VicinalLe w u → w = u`; `∀ u v, VicinalLe u v ∨ VicinalLe v u` | Twins $`w \sim_G u`$, antichain, total preorder (Paper 1 Sec. 2.2; Paper 2 Sec. 2.1) | **Exact match** |
| `SimpleGraph.IsThreshold` | `GraphLie/Basic.lean` | `¬ G.HasInducedP4 ∧ ¬ G.HasInducedC4 ∧ ¬ G.HasInduced2K2` (each requiring 4 pairwise distinct vertices and exact induced edge/non-edge predicates) | Threshold graph: no induced $`P_4, C_4, 2K_2`$ (Paper 1 Lemma 2.5) | **Exact match** |
| `IsTriangleFree` / `IsC4Free` / `MinDegAtLeastTwo` / `MinDegAtLeastThree` | `Basic.lean` (both; `MinDegAtLeastThree` in `GraphLeibniz`) | No $`K_3`$; no (not necessarily induced) $`C_4`$ (`a ≠ c`, `b ≠ d`); $\delta(G) \ge 2$; $\delta(G) \ge 3$ | Triangle-free, $`C_4`$-free, $\delta(G) \ge 2$, $\delta(G) \ge 3$ (Paper 1 Prop. 2.6; Paper 2 Lemma 2.2, Cor. 6.9) | **Exact match** |
| `SimpleGraph.DisjVicinalLe` | `GraphLeibniz/Basic.lean` | `∀ x : Fin n, G.adj w x → G.adj b x ∨ x = b ∨ G.adj c x ∨ x = c` | $`w \preceq^\cup_G \{b, c\} \iff N_G(w) \subseteq N_G[b] \cup N_G[c]`$ (Paper 2 Def. 6.7) | **Exact match** |
| `SimpleGraph.IsConnected` | `Basic.lean` (both) | `∀ u v : Fin n, G.Reachable u v` (inductive reflexive-transitive closure of `G.adj`) | Pairwise reachability on $V$ (coincides with standard connectivity for all nonempty graphs; see Note 1) | **Verified (Note 1)** |

---

## 2. Paper 1 (`GraphLie`): Operator Definitions & 35 Audited Declarations

### 2.1 Core Operator Definitions

| Lean 4 Definition | Module | Lean 4 Specification | Paper 1 Counterpart | Field Class | Status |
|---|---|---|---|---|---|
| `InVicinalInc G A` | `Derivations.lean` | `∀ w u, ¬ G.VicinalLe w u → A w u = 0` | $`\mathrm{Inc}_k(V, \preceq_G)`$ (Def. 3.1) | `CommField` | **Exact match** |
| `inducedEdgeMat G A e' e` | `Derivations.lean` | `(A e'.u e.u * δ(e.v, e'.v) - A e'.v e.u * δ(e.v, e'.u)) + (δ(e.u, e'.u) * A e'.v e.v - δ(e.u, e'.v) * A e'.u e.v)` | $`\widehat{A}(e_{uv}) = [A(u), v] + [u, A(v)]`$ (Eq. (3)) | `CommField` | **Exact match** |
| `IsDerivation G D` | `Derivations.lean` | `∀ x y, D([x,y]) = [D(x), y] + [x, D(y)]` | $`D \in \mathrm{Der}(\mathfrak{n}_G)`$ (Thm. 3.2) | `CommField` | **Exact match** |
| `ContainsSplitBorel G K` | `Derivations.lean` | `∃ P Pinv, IsInvertibleMat P Pinv ∧ ∀ U, IsUpperTri U → InVicinalInc G (P * U * Pinv)` | $`\exists P \in \mathrm{GL}(V_k), P\mathfrak{b}_{\mathrm{std}}P^{-1} \subseteq \mathrm{Inc}_k(V, \preceq_G)`$ (Thm. 3.5) | `CommField` | **Exact match** |
| `IsBiderivation G δ` | `Biderivations.lean` | `(∀ y, IsDerivation G (δ.fixRight y)) ∧ (∀ x, IsDerivation G (δ.fixLeft x))` | $`\delta \in \mathrm{Bider}(\mathfrak{n}_G)`$ (Sec. 4) | `CommField` | **Exact match** |
| `IsSkewSymm δ` | `Biderivations.lean` | `∀ x y, δ(x, y) = -δ(y, x)` | $`\delta \in \mathrm{Bider}^-(\mathfrak{n}_G)`$ (Sec. 4, used only under `FieldNotTwo`) | `CommField` (theorems use `FieldNotTwo`) | **Exact match** |
| `InVicinalInc2 G T` | `Biderivations.lean` | `∀ w u v, (¬ VicinalLe w u ∨ ¬ VicinalLe w v) → T w u v = 0` | $`\mathrm{Inc}_k^{(2)}(V, \preceq_G)`$ (Def. 4.1) | `CommField` | **Exact match** |
| `IsQuasiDerivation G D` | `CentroidAndGeneralized.lean` | `∃ D', ∀ x y, D'([x,y]) = [D x, y] + [x, D y]` | $`D \in \mathrm{QDer}(\mathfrak{n}_G)`$ (Sec. 5) | `CommField` | **Exact match** |
| `IsGeneralizedDerivation G D` | `CentroidAndGeneralized.lean` | `∃ D' D'', ∀ x y, D''([x,y]) = [D x, y] + [x, D' y]` | $`D \in \mathrm{GDer}(\mathfrak{n}_G)`$ (Sec. 5) | `CommField` | **Exact match** |
| `IsCentroid G φ` | `CentroidAndGeneralized.lean` | `∀ x y, φ([x,y]) = [φ(x), y] ∧ φ([x,y]) = [x, φ(y)]` | $`\phi \in \mathrm{Cent}(\mathfrak{n}_G)`$ (Sec. 5) | `CommField` | **Exact match** |
| `IsQuasiCentroid G φ` | `CentroidAndGeneralized.lean` | `∀ x y, [φ(x), y] = [x, φ(y)]` | $`\phi \in \mathrm{QCent}(\mathfrak{n}_G)`$ (Sec. 5) | `CommField` | **Exact match** |
| `IsCommutingMap G ψ` | `CentroidAndGeneralized.lean` | `∀ x, [ψ(x), x] = 0` | $`\psi \in \mathrm{Comm}(\mathfrak{n}_G)`$ (Sec. 5) | `CommField` | **Exact match** |

### 2.2 Complete Audit of All 35 Declarations in `GraphLie/Verify.lean`

| # | Lean 4 Declaration | Field Class | Paper 1 Reference | Audit Verdict |
|---|---|---|---|---|
| 1 | `SimpleGraph.vicinalLe_refl` | none | Lemma 2.4 (reflexivity) | **Exact match** |
| 2 | `SimpleGraph.vicinalLe_trans` | none | Lemma 2.4 (transitivity) | **Exact match** |
| 3 | `SimpleGraph.isTwin_iff_true_or_false_twin` | none | Lemma 2.4 (true/false twin split) | **Exact match** |
| 4 | `SimpleGraph.isThreshold_iff_vicinalTotal` | none | Lemma 2.5 (Chvátal–Hammer) | **Exact match** |
| 5 | `SimpleGraph.girth_ge_five_vicinal_antichain` | none | Prop. 2.6 | **Exact match** |
| 6 | `GraphLieAlg.bracket_self` | `CommField` | Def. 2.1 (alternating) | **Exact match** |
| 7 | `GraphLieAlg.bracket_antisymm` | `CommField` | Def. 2.1 (skew-symmetric) | **Exact match** |
| 8 | `GraphLieAlg.bracket_two_step` | `CommField` | Def. 2.1 (2-step nilpotent) | **Exact match** |
| 9 | `GraphLieAlg.bracket_jacobi` | `CommField` | Def. 2.1 (Jacobi identity) | **Exact match** |
| 10 | `GraphLieAlg.isCentral_iff` | `CommField` | Prop. 2.2 ($`\mathfrak{z}(\mathfrak{n}_G) = V_k^{\mathrm{iso}} \oplus E_k`$) | **Exact match** |
| 11 | `vicinalInc_closed_mul` | `CommField` | Sec. 3 (associative subalgebra) | **Exact match** |
| 12 | `vicinalInc_closed_comm` | `CommField` | Sec. 3 (Lie subalgebra) | **Exact match** |
| 13 | `isDerivation_iff` | `CommField` | Thm. 3.2(1)–(3) | **Exact match** |
| 14 | `mkDerivation_isDerivation` | `CommField` | Thm. 3.2 (construction) | **Exact match** |
| 15 | `eq_mkDerivation_of_isDerivation` | `CommField` | Thm. 3.2 (bijection) | **Exact match** |
| 16 | `comm_isDerivation` | `CommField` | Thm. 3.2 (Lie bracket closure) | **Exact match** |
| 17 | `comm_matA_of_isDerivation` | `CommField` | Thm. 3.2 ($`V_k`$-block Lie homomorphism) | **Exact match** |
| 18 | `isAntichain_iff_vicinalInc_diagonal` | `CommField` | Cor. 3.3(2) | **Exact match** |
| 19 | `isComplete_or_empty_iff_vicinalInc_all` | `CommField` | Cor. 3.3(3) | **Exact match** |
| 20 | `isThreshold_iff_parabolic_vicinalInc` | `CommField` | Thm. 3.5 (vertex-permutation Borel) | **Exact match** |
| 21 | `isThreshold_iff_contains_split_borel` | `CommField` | Thm. 3.5 (basis-free parabolicity) | **Exact match** |
| 22 | `mkBiderivation_isBiderivation` | `CommField` | Thm. 4.2 (construction) | **Exact match** |
| 23 | `isBiderivation_tensorT_in_vicinalInc2` | `CommField` | Thm. 4.2 ($`T \in \mathrm{Inc}_k^{(2)}`$) | **Exact match** |
| 24 | `isBiderivation_edge_edge` | `CommField` | Thm. 4.2 ($`\delta(E_k, E_k) = 0`$) | **Exact match** |
| 25 | `eq_mkBiderivation_of_isBiderivation` | `CommField` | Thm. 4.2 (bijection) | **Exact match** |
| 26 | `skewBider_derived_iff_antichain` | `FieldNotTwo` | Thm. 4.3 (values in $`[\mathfrak{n}_G, \mathfrak{n}_G] = E_k`$) | **Exact match** |
| 27 | `girth_ge_five_rigidity` | `FieldNotTwo` | Cor. 4.4 | **Exact match** |
| 28 | `isQuasiDerivation_iff` | `CommField` | Thm. 5.1(1) | **Exact match** |
| 29 | `isCommutingMap_iff_isQuasiCentroid` | `FieldNotTwo` | Thm. 5.2(1) ($`\mathrm{Comm} = \mathrm{QCent}`$) | **Exact match** |
| 30 | `isQuasiCentroid_iff` | `FieldNotTwo` | Thm. 5.2(1)(a)–(c) | **Exact match** |
| 31 | `isQuasiCentroid_implies_isQuasiDerivation` | `FieldNotTwo` | Thm. 5.1(2) ($`\mathrm{QCent} \subseteq \mathrm{QDer}`$) | **Exact match** |
| 32 | `isGeneralizedDerivation_iff_isQuasiDerivation` | `FieldNotTwo` | Thm. 5.1(2) ($`\mathrm{GDer} = \mathrm{QDer}`$) | **Exact match** |
| 33 | `isCentroid_iff` | `FieldNotTwo` | Thm. 5.2(2) | **Exact match** |
| 34 | `isConnected_iff_small_centroid` | `FieldNotTwo` | Thm. 5.3 ((1) $\iff$ (2)); takes `(u0 : Fin n)` + `hnoiso`, equivalent to $\lvert V\rvert \ge 2$ & $`V^{\mathrm{iso}} = \emptyset`$ | **Exact match** |
| 35 | `isConnected_iff_standard_commuting` | `FieldNotTwo` | Thm. 5.3 ((1) $\iff$ (3)); takes `(u0 : Fin n)` + `hnoiso` | **Exact match** |

---

## 3. Paper 2 (`GraphLeibniz`): Cohomology Definitions & 31 Audited Declarations

### 3.1 Core Cohomology & Equivariant Definitions

| Lean 4 Definition | Module | Lean 4 Specification | Paper 2 Counterpart | Field Class | Status |
|---|---|---|---|---|---|
| `IsInvariantSymForm G B` | `InvariantForms.lean` | `IsSymForm B ∧ ∀ x y z, B([x,z], y) + B(x, [y,z]) = 0` | $`B \in (S^2\mathfrak{n}_G^*)^{\mathfrak{n}_G} := \mathrm{Bil}^{\mathrm{sym}}(\mathfrak{n}_G, k)^{\mathfrak{n}_G}`$ (Eq. (6)) | `CommField` | **Exact match** |
| `triCoeff G τ e w` | `InvariantForms.lean` | `+τ e.u e.v w` ($v < w$), `-τ e.u w e.v` ($u < w < v$), `+τ w e.u e.v` ($w < u$) if `{u,w},{v,w} ∈ E`, else `0` | $`\gamma_\tau((u,v), w)`$ (Eq. (7)) | `CommField` | **Exact match** |
| Cartan–Koszul map | `InvariantForms.lean` | Inlined directly as `B.toFun (x.bracket y) z` in `isTriangleFree_iff_cartanKoszul_zero` | $`\Theta(B)(x,y,z) = B([x,y], z)`$ (Thm. 3.3) | `CommField` | **Exact match** |
| `d2Leibniz ψ x y z` | `LeibnizCohomology.lean` | `([x, ψ(y,z)] + [ψ(x,z), y] - [ψ(x,y), z]) + (ψ(x, [y,z]) + ψ([x,z], y) - ψ([x,y], z))` | $`(d^2\varphi)(x,y,z)`$ (Eq. (3)) | `FieldNotTwo` | **Exact match** |
| `IsPirashviliRel0 G ψ` | `LeibnizCohomology.lean` | `IsSymBilin ψ ∧ (d²ψ antisymm in (x,y)) ∧ (d²ψ antisymm in (y,z))` | $`\psi \in H^0_{\mathrm{rel}}(\mathfrak{n}_G, \mathfrak{n}_G)`$ (Eq. (5); equivalent to $`d^2\psi \in C^3_{\mathrm{CE}}`$ over `FieldNotTwo`) | `FieldNotTwo` | **Exact match** |
| `IsSymLeibniz2Cocycle G ψ` | `LeibnizCohomology.lean` | `IsSymBilin ψ ∧ ∀ x y z, d2Leibniz ψ x y z = 0` | $`\psi \in ZL^2_0(\mathfrak{n}_G, \mathfrak{n}_G)`$ (Prop. 4.1(ii)) | `FieldNotTwo` | **Exact match** |
| `triangleLift G ψ` | `LeibnizCohomology.lean` | `∑_{e=(u,v)} ∑_{w : v < w, adj u w, adj v w} (x_e y_w - x_w y_e) · ψ(e, v_w)` | $`\eta = \mathrm{triangleLift}(\psi)`$ (Eq. (9)) | `FieldNotTwo` | **Exact match** |
| `triangleLiftTriv G B` | `LeibnizCohomology.lean` | Scalar version of `triangleLift` for `B : BilinForm G K` with `d2LeibnizTriv` | $`\eta_B`$ (Thm. 4.2(ii)) | `FieldNotTwo` | **Exact match** |
| `IsEquivariantSym G Φ` | `EquivariantSym.lean` | `IsSymBilin Φ ∧ ∀ x y z, [Φ(x,y), z] = Φ([x,z], y) + Φ(x, [y,z])` | $`\Phi \in \mathrm{Hom}_{\mathfrak{n}_G}(S^2\mathfrak{n}_G, \mathfrak{n}_G)`$ (Sec. 5) | `FieldNotTwo` | **Exact match** |
| `IsEdgeConst` / `mkKappa` / `mkStandardKappa` | `EquivariantSym.lean` | `∀ u w v, adj u w → L u v = L w v`; $`\kappa_L`$; $`\kappa_\lambda(x,y) = \lambda(x)y + \lambda(y)x`$ | Edge-constant table $L$, $`\kappa_L`$, standard map (Sec. 5, Thm. 5.1 & 5.3) | `FieldNotTwo` | **Exact match** |
| `d1CE`, `d2CE`, `IsAltBilinCF`, `IsLie2CocycleCF` | `GradedDeformations.lean` | `d¹f(x,y) = [f x, y] + [x, f y] - f([x,y])`; `d²φ` (Eq. (3)); strict alternation `∀ x, φ(x, x) = 0` | Characteristic-free Chevalley–Eilenberg complex (Sec. 2.2 & Sec. 6) | `CommField` | **Exact match** |
| `IsWeightZeroBilin` / `IsWeightZeroLin` | `GradedDeformations.lean` | `φ` maps $`V_k \times V_k \to E_k`$ (zero on $`E_k`$ and zero $`V_k`$-output); `f` preserves $`V_k`$ and $`E_k`$ | $`C^2_{\mathrm{CE}}(\mathfrak{n}_G, \mathfrak{n}_G)_0`$ and $`C^1_{\mathrm{CE}}(\mathfrak{n}_G, \mathfrak{n}_G)_0`$ (Sec. 6.1) | `CommField` | **Exact match** |
| `IsWeightNegThreeBilin` | `GradedDeformations.lean` | `φ` maps $`E_k \times E_k \to V_k`$ (zero on $`V_k`$ and zero $`E_k`$-output) | $`C^2_{\mathrm{CE}}(\mathfrak{n}_G, \mathfrak{n}_G)_{-3}`$ (Sec. 6.2) | `CommField` | **Exact match** |
| `IsWeightNegTwoBilin` / `negTwoMatA` | `GradedDeformations.lean` | `φ(V,V)=0`, `φ(V,E), φ(E,V) ⊆ V`, `φ(E,E) ⊆ E`; `(A_e)_{w,u} = φ(v_u, e)_w` | $`C^2_{\mathrm{CE}}(\mathfrak{n}_G, \mathfrak{n}_G)_{-2}`$ and $`A_e`$ (Sec. 6.3) | `CommField` | **Exact match** |
| `weightNegOne1Cochain` / `weightNegOne2Cochain` / `InDisjVicinalInc` / `InZ2Triv` / `liftBeta` | `WeightNegOne.lean` | Weight-$-1$ `LinMap`/`BilinMap` blocks $(\alpha, \beta)$, $`\mathrm{Inc}_k^\cup(G)`$, $`Z^2_{\mathrm{CE}}(\mathfrak{n}_G, k)_{-3}`$, and characteristic-free right inverse `liftBeta` | Sec. 6.4 (Def. 6.7, Thm. 6.8) | `CommField` | **Exact match** |

### 3.2 Complete Audit of All 31 Declarations in `GraphLeibniz/Verify.lean`

| # | Lean 4 Declaration | Field Class | Paper 2 Reference | Audit Verdict |
|---|---|---|---|---|
| 1 | `SimpleGraph.girth_ge_five_vicinal_antichain` | none | Lemma 2.2(ii) | **Exact match** |
| 2 | `SimpleGraph.minDegAtLeastTwo_of_vicinalAntichain` | none | Lemma 2.2(i) (first clause, explicit `2 ≤ n` guard) | **Exact match** |
| 3 | `SimpleGraph.hasNoIsolatedEdge_of_vicinalAntichain` | none | Lemma 2.2(i) (second clause, all $n \in \mathbb{N}$) | **Exact match** |
| 4 | `SimpleGraph.girth_ge_five_minDeg3_disjVicinal_iff` | none | Cor. 6.9(ii) ($`w \preceq^\cup_G \{b, c\} \iff w \in \{b, c\}`$) | **Exact match** |
| 5 | `GraphLieAlg.bracket_jacobi` | `CommField` | Def. 2.1 | **Exact match** |
| 6 | `GraphLieAlg.isCentral_iff` | `CommField` | Sec. 2.1 ($`\mathfrak{z}(\mathfrak{n}_G) = I_k \oplus E_k`$) | **Exact match** |
| 7 | `mkInvariantSymForm_isInvariant` | `CommField` | Thm. 3.1 (forward direction, arbitrary field $k$) | **Exact match** |
| 8 | `eq_mkInvariantSymForm` | `CommField` | Thm. 3.1 (surjectivity / reconstruction, arbitrary field $k$) | **Exact match** |
| 9 | `isTriangleFree_iff_cartanKoszul_zero` | `CommField` | Thm. 3.3 (arbitrary field $k$) | **Exact match** |
| 10 | `isPirashviliRel0_iff_central_inv` | `FieldNotTwo` | Prop. 4.1(i) | **Exact match** |
| 11 | `isSymLeibniz2Cocycle_iff` | `FieldNotTwo` | Prop. 4.1(ii) | **Exact match** |
| 12 | `universal_pirashvili_splitting` | `FieldNotTwo` | Thm. 4.2(i) (cochain-level lift; see Note 4) | **Exact match** |
| 13 | `triangleFree_iff_no_coupled_leibniz` | `FieldNotTwo` | Thm. 4.4(ii) | **Exact match** |
| 14 | `universal_pirashvili_splitting_trivial` | `FieldNotTwo` | Thm. 4.2(ii) (cochain-level lift; see Note 4) | **Exact match** |
| 15 | `mkKappa_isEquivariantSym` | `FieldNotTwo` | Thm. 5.1(i) | **Exact match** |
| 16 | `equivariantSym_decomp` | `FieldNotTwo` | Thm. 5.1(ii) (existence; see Note 2) | **Verified (Note 2)** |
| 17 | `isConnected_iff_standard_equivariantSym` | `FieldNotTwo` | Thm. 5.3 (see Note 1) | **Verified (Note 1)** |
| 18 | `weightZero_every_cochain_is_cocycle` | `CommField` | Thm. 6.1(i) (strictly stronger; see Note 3) | **Verified (Note 3)** |
| 19 | `weightZero_coboundary_ker_iff_der0` | `CommField` | Thm. 6.1(ii) | **Exact match** |
| 20 | `weightNegThree_vanishing` | `CommField` | Thm. 6.3 | **Exact match** |
| 21 | `weightNegTwo_inVicinalInc` | `CommField` | Thm. 6.4(i) | **Exact match** |
| 22 | `weightNegTwo_edge_edge_eq` | `CommField` | Thm. 6.4(ii) (Eq. (13)) | **Exact match** |
| 23 | `weightNegTwo_vanishing_of_antichain` | `CommField` | Thm. 6.4(iii) | **Exact match** |
| 24 | `girth_ge_five_weightNegTwo_vanishing` | `CommField` | Cor. 6.5 | **Exact match** |
| 25 | `d1NegOne_injective` | `CommField` | Thm. 6.8(i) (injectivity of $`d^1_{-1}`$) | **Exact match** |
| 26 | `gaugeShiftAlpha_vanishes_on_edges` | `CommField` | Thm. 6.8(i) (gauge fixing $`\alpha\vert_E = 0`$) | **Exact match** |
| 27 | `weightNegOne_gauge_shift_eq` | `CommField` | Thm. 6.8(i) (exact coboundary shift identity) | **Exact match** |
| 28 | `weightNegOne_isLie2Cocycle_iff` | `CommField` | Thm. 6.8(ii) (Eq. (16) cocycle equivalence) | **Exact match** |
| 29 | `weightNegOne_alpha_in_disjVicinalInc` | `CommField` | Thm. 6.8(ii) (necessity of $`\mathrm{Inc}_k^\cup(G)`$) | **Exact match** |
| 30 | `weightNegOne_pureBeta_iff` | `CommField` | Thm. 6.8(ii) (pure-$\beta$ kernel $`Z^2_{\mathrm{CE}}(\mathfrak{n}_G, k)_{-3} \otimes E_k`$) | **Exact match** |
| 31 | `liftNegOne_isLie2Cocycle` | `CommField` | Thm. 6.8(ii) (explicit characteristic-free right inverse) | **Exact match** |

---

## 4. Paper 3 (`GraphDeformations`): Deformation Definitions & 39 Audited Declarations

All 39 top-level declarations in [`paper3/lean/GraphDeformations/Verify.lean`](paper3/lean/GraphDeformations/Verify.lean) (spanning `Basic.lean`, `LieAlgebra.lean`, `WeightNegOne.lean`, `Integrability.lean`, `WeightNegTwoModular.lean`, and `WeightNegTwoComplete.lean`) were audited via `#check @...` and `#print axioms`:

| # | Lean 4 Theorem | Field Class | Paper 3 Result | Audit Status |
|---|---|---|---|---|
| 1 | `SimpleGraph.vicinalLe_compl_iff` | Combinatorial | Thm. 3.1(i) ($`u \preceq_{\overline{G}} w \iff w \preceq_G u`$) | **Exact match** |
| 2 | `SimpleGraph.edgeCount_compl_add` | Combinatorial | Sec. 3 ($`\bar{m} + m = \binom{n}{2}`$) | **Exact match** |
| 3 | `SimpleGraph.vicinalCount_compl` | Combinatorial | Thm. 3.1(i) ($`\lvert \preceq_{\overline{G}} \rvert = \lvert \preceq_G \rvert`$) | **Exact match** |
| 4 | `SimpleGraph.weightZero_dim_compl` | Combinatorial | Thm. 3.3 ($`\dim H^2_{\mathrm{CE}, 0}(\overline{G}) = \dim H^2_{\mathrm{CE}, 0}(G)`$) | **Exact match** |
| 5 | `SimpleGraph.graded_two_step_rigid_iff_of_ge_five` | Combinatorial | Thm. 4.1 (complete classification for $n \ge 5$; $n \le 4$ checked directly) | **Exact match (Note 5)** |
| 6 | `SimpleGraph.two_mul_nonEdgeCount_le_disjVicinalCount` | Combinatorial | Thm. 4.4(i) ($`2\bar{m} \le \lvert \preceq^\cup_G \rvert`$) | **Exact match** |
| 7 | `SimpleGraph.disjVicinalCount_le_n_mul_nonEdgeCount` | Combinatorial | Thm. 4.4(i) ($`\lvert \preceq^\cup_G \rvert \le n\bar{m}`$) | **Exact match** |
| 8 | `SimpleGraph.disjVicinalCount_zero_iff_complete` | Combinatorial | Thm. 4.4(ii) ($`\lvert \preceq^\cup_G \rvert = 0 \iff G \cong K_n`$) | **Exact match** |
| 9 | `SimpleGraph.disjVicinalLe_all_iff_indepTriple_isolated` | Combinatorial | Thm. 4.4(iv) (upper-bound extremality characterization) | **Exact match** |
| 10 | `SimpleGraph.isDisjVicinalAntichain_of_girth5_minDeg3` | Combinatorial | Thm. 4.4(iii) (girth $\ge 5$, $\delta \ge 3$ criterion) | **Exact match** |
| 11 | `SimpleGraph.disjVicinalCount_eq_two_mul_of_antichain` | Combinatorial | Thm. 4.4(iii) ($`\lvert \preceq^\cup_G \rvert = 2\bar{m}`$ on disjunctive antichains) | **Exact match** |
| 12 | `bracket_self` | `CommField` | Def. 2.1 (strict alternation $`[x, x] = 0`$) | **Exact match** |
| 13 | `bracket_antisymm` | `CommField` | Def. 2.1 (skew-symmetry) | **Exact match** |
| 14 | `bracket_jacobi` | `CommField` | Def. 2.1 (Jacobi identity) | **Exact match** |
| 15 | `inVicinalInc_compl_negTranspose_iff` | `CommField` | Thm. 3.1(ii) ($`A \mapsto -A^\top`$ maps $`\mathrm{Inc}_k(G) \xrightarrow{\sim} \mathrm{Inc}_k(\overline{G})`$) | **Exact match** |
| 16 | `negTranspose_matComm` | `CommField` | Thm. 3.1(ii) ($`-[A, B]^\top = [-A^\top, -B^\top]`$) | **Exact match** |
| 17 | `d1CE_weightZero_nonEdge` | `CommField` | Prop. 3.2 (Eq. (6) orbit-tangent formula on $`\overline{E}`$) | **Exact match** |
| 18 | `d1CE_weightZero_edge_of_B` | `CommField` | Prop. 3.2 ($`d^1_0(0, B)`$ kills edge components freely) | **Exact match** |
| 19 | `complTranspose_orbitTangent` | `CommField` | Thm. 3.3 (Eq. (7) $`\Phi(A \cdot K_G) = A^\top \cdot K_{\overline{G}}`$) | **Exact match** |
| 20 | `complTranspose_inOrbitTangent_iff` | `CommField` | Thm. 3.3 (Eq. (8) descent to $`H^2_{\mathrm{CE}, 0}(G) \xrightarrow{\sim} H^2_{\mathrm{CE}, 0}(\overline{G})`$) | **Exact match** |
| 21 | `orbitTangent_eq_zero_of_inVicinalInc` | `CommField` | Prop. 3.2 ($`\mathrm{Inc}_k(G)`$ stabilizes $`K_G`$) | **Exact match** |
| 22 | `d1NegOne_injective` | `CommField` | Sec. 4 (self-contained weight-$-1$ $`d^1_{-1}`$ injectivity) | **Exact match** |
| 23 | `gaugeShiftAlpha_vanishes_on_edges` | `CommField` | Sec. 4 (weight-$-1$ gauge fixing $`\alpha\vert_E = 0`$) | **Exact match** |
| 24 | `d2CE_weightNegOne_vBasis` | `CommField` | Sec. 4 (basis formula for $`d^2_{-1}`$) | **Exact match** |
| 25 | `weightNegOne_alpha_in_disjVicinalInc` | `CommField` | Sec. 4 (necessity of $`\mathrm{Inc}_k^\cup(G)`$) | **Exact match** |
| 26 | `weightNegOne_pureBeta_iff` | `CommField` | Sec. 4 (pure-$\beta$ kernel $`Z^2_{\mathrm{triv}}(G) \otimes E_k`$) | **Exact match** |
| 27 | `liftNegOne_isCocycle` | `CommField` | Sec. 4 (explicit characteristic-free right inverse) | **Exact match** |
| 28 | `weightZero_exact_deformation` | `CommField` | Prop. 5.1 (linear integrability in weight $0$) | **Exact match** |
| 29 | `pureBeta_commuting_exact_deformation` | `CommField` | Thm. 5.2 (linear integrability of commuting pure-$\beta$ cocycles) | **Exact match** |
| 30 | `explicit_non_nilpotent_deformation` | `CommField` | Thm. 5.3 (exact $2$-step solvable non-nilpotent deformation, $`\mathrm{ad}_{\mu_t}(v_{u_0})^r(e_0) = t^r e_0`$) | **Exact match** |
| 31 | `weightNegTwo_isolated_block_decouples` | `CommField` | Thm. 6.1 (decoupled $`Z^2_{\mathrm{triv}}(G) \otimes V^{\mathrm{iso}}_k`$ summand) | **Exact match** |
| 32 | `weightNegTwo_component_block_diagonal` | `CommField` | Thm. 6.1 (cross-component vanishing of $\gamma, \delta$) | **Exact match (Note 5)** |
| 33 | `complete_symForm_weightNegTwo_isCocycle` | `CommField` | Thm. 6.2(i) (universal $`\mathrm{Bil}_{\mathrm{sym}}(V_k)`$ family on $`K_n`$) | **Exact match** |
| 34 | `charThree_triangle_weightNegTwo_isCocycle` | `CharThree` | Thm. 6.3 ($\mathrm{char}(k) = 3$ triangle $3$-form anomaly) | **Exact match** |
| 35 | `charTwo_leaf_weightNegTwo_isCocycle` | `CharTwo` | Thm. 6.6 ($\mathrm{char}(k) = 2$ single-leaf cherry anomaly) | **Exact match** |
| 36 | `complete_weightNegTwo_exhaustion_charNeThree` | `CommField` (`1+1+1 ≠ 0`) | Thm. 6.2(ii) (complete $`K_n`$ exhaustion for $\mathrm{char}(k) \neq 3$, all $n \ge 2$) | **Exact match** |
| 37 | `complete_weightNegTwo_exhaustion_of_ge_five` | `CommField` | Thm. 6.2(ii) (complete $`K_n`$ exhaustion for $n \ge 5$, all characteristics) | **Exact match** |
| 38 | `charThree_K4_sym4Form_weightNegTwo_isCocycle` | `CharThree` | Thm. 6.4(ii) (full $10$-dim $\mathrm{char}(k) = 3$ symmetric $4$-form family on $`K_4`$) | **Exact match** |
| 39 | `charTwo_genLeafCherry_weightNegTwo_isCocycle` | `CharTwo` | Thm. 6.6 (generalized $\mathrm{char}(k) = 2$ leaf-cherry anomaly for any leaf $`w_0`$ and non-adjacent $`a, b \in N_G(v)`$) | **Exact match** |

---

## 5. Boundary & Scope Notes (Transparent Audit Remarks)

1. **`SimpleGraph.IsConnected` at $n = 0$ (null graph):**
   Both libraries define `IsConnected` as pairwise reachability `∀ u v : Fin n, G.Reachable u v`, which is vacuously `True` for $n = 0$.
   - In **Paper 1** (`isConnected_iff_small_centroid`, `isConnected_iff_standard_commuting`), Lean requires `(u0 : Fin n)` together with `(hnoiso : ∀ u, ¬ G.IsIsolated u)`. Since an unisolated vertex `u0` must have a distinct neighbor, these two hypotheses are logically equivalent to $|V| \ge 2$ and $`V^{\mathrm{iso}} = \emptyset`$, matching Paper 1 Theorem 5.3 verbatim.
   - In **Paper 2** (`isConnected_iff_standard_equivariantSym`), Lean takes only `(hnoiso : ∀ u, ¬ G.IsIsolated u)` without `(u0 : Fin n)`. At $n = 0$, both sides of the biconditional are vacuously `True` (with `lam := Fin.elim0`, since $`\mathfrak{n}_G = 0`$ is central), so the Lean biconditional holds even for $n = 0$ and coincides identically with Paper 2 Theorem 5.3 on all nonempty graphs ($n \ge 1$, where `hnoiso` forces $n \ge 2$). Paper 2 Section 8 explicitly documents this convention.

2. **Isolated-vertex normalization & direct-sum uniqueness in `equivariantSym_decomp` (Paper 2 Thm. 5.1):**
   In Paper 2 Theorem 5.1, the table $`L_\Phi`$ is normalized to $`L_\Phi(w, u) = 0`$ on isolated vertices $`w \in I`$ so that $`H^0_{\mathrm{rel}}(\mathfrak{n}_G, \mathfrak{n}_G) \cap \mathcal{K}(G) = 0`$ and the decomposition $`\Phi = \Psi + \kappa`$ is unique. In Lean, `equivariantSymTable Φ` leaves isolated-vertex entries un-zeroed (which preserves `IsEdgeConst` because isolated vertices have no incident edges, and subtracting `mkKappa` yields a central-valued `IsPirashviliRel0` remainder). Thus `equivariantSym_decomp` formally verifies the existence of the decomposition $`\mathrm{Hom}_{\mathfrak{n}_G}(S^2\mathfrak{n}_G, \mathfrak{n}_G) = H^0_{\mathrm{rel}}(\mathfrak{n}_G, \mathfrak{n}_G) + \mathcal{K}(G)`$, while direct-sum uniqueness ($`H^0_{\mathrm{rel}} \cap \mathcal{K}(G) = 0`$) and the dimension formula $`n \cdot c_{\ge 2}(G)`$ are proved directly in Paper 2 p. 12 and cross-checked on all 208 graphs with $|V| \le 6$ in [`paper2/scripts/verify_cohomology.py`](paper2/scripts/verify_cohomology.py).

3. **Extra generality of `weightZero_every_cochain_is_cocycle` (Paper 2 Thm. 6.1(i)):**
   Lean's `weightZero_every_cochain_is_cocycle` proves `d2CE φ x y z = 0` for *every* weight-$0$ bilinear map `IsWeightZeroBilin φ`, without requiring `IsAltBilinCF φ`. This is strictly stronger than Paper 2 Theorem 6.1(i), which restricts to alternating $2$-cochains $`\varphi \in C^2_{\mathrm{CE}}(\mathfrak{n}_G, \mathfrak{n}_G)_0`$.

4. **Cochain-level vs. quotient-cohomology & dimension scope (explicitly disclosed in all three papers):**
   As stated in Paper 1 Section 7, Paper 2 Section 8, and Paper 3 Section 8, none of the three zero-dependency Lean libraries constructs quotient cohomology vector spaces ($`H^p_{\mathrm{CE}}, HL^2`$), characteristic-$0$ Levi decompositions (Paper 1 Cor. 3.3(1)), or finite-dimensional vector-space cardinality formulas $`\dim_k(\cdot)`$. Instead, Lean formally machine-checks every underlying cochain/operator characterization, block reconstruction, orbit-tangent intertwining identity, exact finite-parameter Lie bracket deformation, modular cocycle construction, and combinatorial count theorem, while the zero-dependency Python scripts [`paper1/scripts/verify_dimensions.py`](paper1/scripts/verify_dimensions.py), [`paper2/scripts/verify_cohomology.py`](paper2/scripts/verify_cohomology.py), and [`paper3/scripts/verify_deformations.py`](paper3/scripts/verify_deformations.py) independently confirm every closed-form dimension formula and modular anomaly census by exact sparse Gaussian elimination over $`\mathbb{F}_{10007}`$, $`\mathbb{F}_2`$, $`\mathbb{F}_3`$, $`\mathbb{F}_5`$, and $`\mathbb{F}_7`$.

5. **Paper 3 scope precision (`graded_two_step_rigid_iff_of_ge_five` and `weightNegTwo_component_block_diagonal`):**
   - `graded_two_step_rigid_iff_of_ge_five` formally proves the infinite classification ($`H^2_{\mathrm{CE}, 0} = 0 \iff m \in \{0, \binom{n}{2}\}`$) for all $n \ge 5$; the finite check across the 18 non-isomorphic graphs on $1 \le n \le 4$ (identifying the 4 sporadic rigid exceptions $`K_2 \sqcup K_1, P_3, 2K_2, C_4`$) is carried out explicitly in Paper 3 Theorem 4.1 and verified exhaustively in [`paper3/scripts/verify_deformations.py`](paper3/scripts/verify_deformations.py).
   - `weightNegTwo_isolated_block_decouples` and `weightNegTwo_component_block_diagonal` formally verify the isolated-vertex decoupling and the cross-component vanishing ($`\gamma(v_u, e)_w = 0`$ whenever $w$ is non-isolated and in a different component from $e$, and $`\delta(e_1, e_2) = 0`$ for edges in different components); the remaining single-component restriction ($`\gamma(v_u, e)_w = 0`$ when $`w, e \in C_i`$ and $`u \notin C_i`$, immediate from Eq. (10) on $`(u, a, b)`$ for $`e = (a, b)`$) and the resulting direct-sum isomorphism are proved in Paper 3 Theorem 6.1 and cross-checked on all 208 graphs ($|V| \le 6$) over $`\mathbb{F}_{10007}, \mathbb{F}_2, \mathbb{F}_3`$.
