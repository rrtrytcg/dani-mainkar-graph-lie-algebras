# Dani–Mainkar Graph Lie Algebras: Operator Theory, Cohomology, Deformations, Integral Forms & Lean 4 Formalizations

[![Verify Lean 4 Proofs & Python Cross-Checks](https://github.com/rrtrytcg/dani-mainkar-graph-lie-algebras/actions/workflows/verify.yml/badge.svg)](https://github.com/rrtrytcg/dani-mainkar-graph-lie-algebras/actions/workflows/verify.yml)
![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0_(zero--dependency)-1B365D)
![Audited Declarations](https://img.shields.io/badge/Audited_Declarations-286_(0_sorry)-1E6B7B)
![License](https://img.shields.io/badge/License-MIT_%2F_CC--BY--4.0-4A607A)
[![Interactive Article](https://img.shields.io/badge/Read_Online-Interactive_Article_%2B_Calculator-1E6B7B)](https://rrtrytcg.github.io/dani-mainkar-graph-lie-algebras/)

> **Read the interactive overview & live Graph Lie Algebra calculator:** [rrtrytcg.github.io/dani-mainkar-graph-lie-algebras](https://rrtrytcg.github.io/dani-mainkar-graph-lie-algebras/) · **Grad students & researchers:** [Open Problems & Research Ideas](https://rrtrytcg.github.io/dani-mainkar-graph-lie-algebras/ideas/)

Research papers, self-contained **zero-dependency Lean 4.36.0** formalizations (no Mathlib required), and exact sparse linear algebra / integer Smith Normal Form verification scripts for $2$-step nilpotent **Dani–Mainkar graph Lie algebras** $`\mathfrak{n}_G = V_k \oplus E_k`$ and their integral lattices $`\mathfrak{n}_G(\mathbb{Z})`$ associated with finite simple graphs $G = (V, E)$.

All 286 top-level audited declarations across all eight zero-`sorry` Lean 4 libraries (`GraphLie` [35] + `GraphLeibniz` [31] + `GraphDeformations` [39] + `GraphIntegralForms` [40] + `Paper5Tier3Cert` [17] + `GraphDeform` [58] + `PirashviliSplit` [18 headline `Verify.lean` prints; 201 theorems vault-audited] + `InfiniteLadders` [48 headline `Verify.lean` prints; 184 theorems vault-audited]) compile cleanly with zero external dependencies, zero `sorryAx`, zero `Lean.ofReduceBool`, and strict standard-axiom compliance (`propext`, `Classical.choice`, `Quot.sound`). Papers 1–8 are automatically built, clean-room kernel-replayed via `leanchecker --fresh`, and axiom-audited on every commit via GitHub Actions; Papers 5–8 are also replayed across five kernel replays (`leanchecker --fresh`, `leanchecker-paranoid --fresh`, `nanoda_bin`, `con-leche`, `con-ron`). See [**`definition_audit.md`**](definition_audit.md) for the side-by-side Lean-to-LaTeX audit of Papers 1–3, Table 1 of [Paper 4](paper4/paper/graph_lie_integral_forms.pdf) for `GraphIntegralForms`, Section 7 of [Paper 5](paper5/paper/hypergraph_3lie_zforms.pdf) for `Paper5Tier3Cert`, Section 6 of [Paper 6](paper6/paper/graph_lie_filtered_deformations.pdf) for `GraphDeform`, Section 6 of [Paper 7](paper7/paper/pirashvili_higher_splitting.pdf) for `PirashviliSplit`, and Section 6.1 of [Paper 8](paper8/paper/nilpotent_spectral_geometry_infinite_ladders.pdf) for `InfiniteLadders`.

---

## Papers in This Series

| # | Title | Read PDF | LaTeX | Lean 4 Library | Python Check |
|---|-------|----------|-------|----------------|--------------|
| **1** | **The Vicinal Preorder Dictionary for Dani–Mainkar Graph Lie Algebras:** *Derivations, Biderivations, and the Leger–Luks Tower* ([`arXiv:2612.26226`](https://arxiv.org/abs/2612.26226)) | [PDF](paper1/paper/graph_lie_vicinal_preorder.pdf) | [.tex](paper1/paper/graph_lie_vicinal_preorder.tex) | [`paper1/lean`](paper1/lean) (`GraphLie`, 35 audited declarations) | [`verify_dimensions.py`](paper1/scripts/verify_dimensions.py) |
| **2** | **Adjoint Leibniz Cohomology, Pirashvili Splitting, and Graded Deformations of Dani–Mainkar Graph Lie Algebras** ([`arXiv:2612.33761`](https://arxiv.org/abs/2612.33761)) | [PDF](paper2/paper/graph_leibniz_cohomology.pdf) | [.tex](paper2/paper/graph_leibniz_cohomology.tex) | [`paper2/lean`](paper2/lean) (`GraphLeibniz`, 31 audited declarations) | [`verify_cohomology.py`](paper2/scripts/verify_cohomology.py) |
| **3** | **Complement Duality, Rigidity, Exact Integrability, and Modular Anomalies in Deformations of Graph Lie Algebras** (DOI: [`10.5281/zenodo.25474215`](https://doi.org/10.5281/zenodo.25474215)) | [PDF](paper3/paper/graph_adjoint_deformations.pdf) | [.tex](paper3/paper/graph_adjoint_deformations.tex) | [`paper3/lean`](paper3/lean) (`GraphDeformations`, 39 audited declarations) | [`verify_deformations.py`](paper3/scripts/verify_deformations.py) |
| **4** | **Flattening-SNF Rigidity, Integral Complement Duality, and Equal-Power Tensor Incomparability for Dani–Mainkar Graph Lie Lattices** (DOI: [`10.5281/zenodo.25474364`](https://doi.org/10.5281/zenodo.25474364)) | [PDF](paper4/paper/graph_lie_integral_forms.pdf) | [.tex](paper4/paper/graph_lie_integral_forms.tex) | [`paper4/lean`](paper4/lean) (`GraphIntegralForms`, 40 audited declarations) | [`verify_integral_forms.py`](paper4/scripts/verify_integral_forms.py) |
| **5** | **Balanced $2\mid 2$ Cut Obstructions, Shifted Borel–Iwasawa Rigidity, and All-Power Border-Restriction Dichotomies for $3$-Uniform Hypergraph $3$-Lie Lattices** (DOI: [`10.5281/zenodo.25484413`](https://doi.org/10.5281/zenodo.25484413)) | [PDF](paper5/paper/hypergraph_3lie_zforms.pdf) | [.tex](paper5/paper/hypergraph_3lie_zforms.tex) | [`paper5/lean`](paper5/lean) (`Paper5Tier3Cert`, 17 theorems) | [`nilplie`](https://github.com/rrtrytcg/nilplie) (`v0.5.0`) |
| **6** | **Filtered Lie Algebras, Higher Obstructions, and Modular Non-Liftable Deformations of Dani–Mainkar Graph Lie Algebras** (DOI: [`10.5281/zenodo.25484661`](https://doi.org/10.5281/zenodo.25484661)) | [PDF](paper6/paper/graph_lie_filtered_deformations.pdf) | [.tex](paper6/paper/graph_lie_filtered_deformations.tex) | [`paper6/lean`](paper6/lean) (`GraphDeform`, 58 audited declarations) | [`verify_deformations.py`](paper6/scripts/verify_deformations.py) |
| **7** | **Universal Degree-1 Pirashvili Splitting for 2-Step Nilpotent Lie Algebras and Prime Obstructions on Heisenberg and Graph Algebras** (DOI: [`10.5281/zenodo.25509815`](https://doi.org/10.5281/zenodo.25509815)) | [PDF](paper7/paper/pirashvili_higher_splitting.pdf) | [.tex](paper7/paper/pirashvili_higher_splitting.tex) | [`paper7/lean`](paper7/lean) (`PirashviliSplit`, 201 theorems; 18 headline `Verify.lean`) | [`verify_pirashvili.py`](paper7/scripts/verify_pirashvili.py) |
| **8** | **Nilpotent Spectral Geometry of Infinite Ladders** (DOI: [`10.5281/zenodo.25888805`](https://doi.org/10.5281/zenodo.25888805)) | [PDF](paper8/paper/nilpotent_spectral_geometry_infinite_ladders.pdf) | [.tex](paper8/paper/nilpotent_spectral_geometry_infinite_ladders.tex) | [`paper8/lean`](paper8/lean) (`InfiniteLadders`, 184 theorems; 48 headline `Verify.lean`) | [`verify_infinite_ladders.py`](paper8/scripts/verify_infinite_ladders.py) |

> **Pre-built arXiv submission tarballs & PDFs** are also attached to the [GitHub Releases](https://github.com/rrtrytcg/dani-mainkar-graph-lie-algebras/releases).

---

## The Combinatorial–Algebraic & Cohomological Dictionary

Three fundamental graph invariants of $G = (V, E)$ ($n = |V|$, $m = |E|$) govern the operator theory, Leibniz cohomology, and graded deformations of $`\mathfrak{n}_G`$:

| Graph Invariant / Property | Field Hypothesis | Exact Algebraic / Cohomological Counterpart in $`\mathfrak{n}_G`$ | Source |
|---|---|---|---|
| **Vicinal preorder** $`w \preceq_G u \iff N_G(w) \subseteq N_G[u]`$ | Arbitrary $k$ | $`\mathrm{Der}(\mathfrak{n}_G) \cong \mathrm{Inc}_k(V, \preceq_G)_{\mathrm{Lie}} \ltimes \mathrm{Hom}_k(V_k, E_k)`$ and $`\dim \mathrm{Bider}(\mathfrak{n}_G) = \sum_w \lvert U_G(w)\rvert^2 + n^2 m`$ | [Paper 1](paper1/README.md) |
| **$G$ is a threshold graph** (no induced $`P_4, C_4, 2K_2`$) | Arbitrary $k$ | $`\mathrm{Der}_0(\mathfrak{n}_G)`$ is a **parabolic** subalgebra of $`\mathfrak{gl}(V_k)`$ (contains a split Borel subalgebra in **some** basis of $`V_k`$) | [Paper 1](paper1/README.md) |
| **Vicinal relations** $`(V, \preceq_G)`$ and $`\preceq^\cup_G`$ in degree 2 | Arbitrary $k$ | $`\dim H^2_{\mathrm{CE}}(\mathfrak{n}_G, \mathfrak{n}_G)_0 = \binom{n}{2}m - n^2 - m^2 + \lvert\preceq_G\rvert`$, $`\dim H^2_{\mathrm{CE}}(\mathfrak{n}_G, \mathfrak{n}_G)_{-1} = m\bigl(nm - \binom{n}{3} + i_3(G)\bigr) + \lvert\preceq^\cup_G\rvert`$, and $`H^2_{\mathrm{CE}}(\mathfrak{n}_G, \mathfrak{n}_G)_{-3} = 0`$ universally | [Paper 2](paper2/README.md) |
| **$`(V, \preceq_G)`$ is an antichain** (e.g., girth $\ge 5$, $\delta \ge 2$) | Arbitrary $k$ ($\mathrm{Bider}^-$: $\mathrm{char}\neq 2$) | $`\mathrm{Der}_0(\mathfrak{n}_G)`$ abelian $\iff$ every skew biderivation maps into $`[\mathfrak{n}_G, \mathfrak{n}_G]`$; and $`H^2_{\mathrm{CE}}(\mathfrak{n}_G, \mathfrak{n}_G)_{-2} = 0`$ over **every** field $k$ | [Paper 1](paper1/README.md), [Paper 2](paper2/README.md) |
| **Triangles** $t(G)$ | $\mathrm{char}(k) \neq 2$ | $`\dim (S^2\mathfrak{n}_G^*)^{\mathfrak{n}_G} = \binom{n+1}{2} + t(G)`$; **universal Pirashvili splitting** ($\delta \equiv 0$) for all graphs $G$ (adjoint & trivial); FMM coupled-cocycle space vanishes iff $G$ is triangle-free | [Paper 2](paper2/README.md) |
| **Nontrivial connected components** $`c_{\ge 2}(G)`$ | $\mathrm{char}(k) \neq 2$ (weight $-2$: all $k$) | $\mathrm{GDer} = \mathrm{QDer}$, $\mathrm{QCent} = \mathrm{Comm}$; two-step symmetric tower $`ZL^2_0 \subseteq H^0_{\mathrm{rel}} \subseteq \mathrm{Hom}_{\mathfrak{n}_G}(S^2\mathfrak{n}_G, \mathfrak{n}_G)`$ with second quotient $`n \cdot c_{\ge 2}(G)`$; exact weight-$-2$ splitting $`H^2_{\mathrm{CE}, -2}(\mathfrak{n}_G) \cong (Z^2_{\mathrm{triv}}(G) \otimes V^{\mathrm{iso}}_k) \oplus \bigoplus_i H^2_{\mathrm{CE}, -2}(\mathfrak{n}_{C_i})`$ | [Paper 1](paper1/README.md), [Paper 2](paper2/README.md), [Paper 3](paper3/README.md) |
| **Graph complementation** $`G \leftrightarrow \overline{G}`$ | Arbitrary $k$ | $`(V, \preceq_{\overline{G}}) = (V, \preceq_G)^{\mathrm{op}}`$, $`\mathrm{Der}_0(\mathfrak{n}_G) \cong \mathrm{Der}_0(\mathfrak{n}_{\overline{G}})`$ ($`A \mapsto -A^\top`$), and Grassmannian transposition self-duality $`H^2_{\mathrm{CE}}(\mathfrak{n}_G, \mathfrak{n}_G)_0 \xrightarrow{\sim} H^2_{\mathrm{CE}}(\mathfrak{n}_{\overline{G}}, \mathfrak{n}_{\overline{G}})_0`$; graded $2$-step rigid iff $`G \in \{K_n, \overline{K_n}\} \cup \{K_2 \sqcup K_1, P_3, 2K_2, C_4\}`$ | [Paper 3](paper3/README.md) |
| **Exact integrability & modular anomalies** | Arbitrary $k$ (jumps: $\mathrm{char} = 2, 3$) | Weight-$0$ and commuting pure-$\beta$ weight-$-1$ cocycles integrate linearly; every $m \ge 1$ graph deforms linearly into a non-nilpotent $2$-step solvable Lie algebra; full rigidity iff $\lvert V\rvert \le 1$; complete $`K_n`$ ($\mathrm{char}\neq 3$ or $n \ge 5$, plus $`K_3: 6 \to 9`$ and $`K_4: 10 \to 20`$ in $\mathrm{char} = 3$) and $`S_r`$ ($`r(r+1) \to r\binom{r+1}{2}`$ in $\mathrm{char} = 2$) classifications in $`H^2_{\mathrm{CE}, -2}`$ | [Paper 3](paper3/README.md) |
| **Integral lattices, complement duality & threshold rigidity** | Over $\mathbb{Z}$ (mod-$p$ radical $\mathcal{N}$) | Universal trivial flattening SNFs $(1^{n_{\ge 1}}, 1^{n_{\ge 1}}, 1^m)$; annihilator duality $`U \mapsto U^\perp`$ gives $\mathrm{GL}_n(\mathbb{Z})$-orbit bijection between saturated $\mathbb{Z}$-forms of $`\mathfrak{n}_G(\mathbb{Q})`$ and $`\mathfrak{n}_{\overline{G}}(\mathbb{Q})`$; **every threshold graph $G$ is flattening-SNF rigid**; unified family $`L_G(d)`$ gives infinite flattening-SNF-trivial antichains under $\le_{\mathbb{Z}}$ for all $`G \in \{2K_2, P_4, C_4\}`$ across every equal tensor power $N \ge 1$ (and lifts to $`H \sqcup 2K_2`$) | [Paper 4](paper4/README.md) |
| **Shifted $k$-uniform hypergraphs & balanced $2\mid 2$ cuts** | Over $\mathbb{Z}$ and $\mathbb{F}_p$ | Every shifted $k$-uniform hypergraph ($k \ge 2$) is graded commutator-saturated $\mathbb{Z}$-form rigid via Borel–Iwasawa factorization; mod-$p$ $1$- and $2$-shadow criteria determine all seven $3$-Lie flattening SNFs; balanced $2\mid 2$ channel compression vs. full matrix-algebra dichotomy proves $`T_1^{\otimes N} \not\trianglelefteq_K T_2^{\otimes N}`$ and $`T_1^{\otimes N} \not\le_{\mathbb{Z}} T_2^{\otimes N}`$ for every equal power $N \ge 1$ | [Paper 5](paper5/README.md) |
| **Minimum degree $\delta(G) \ge 2$, UCT torsion & matching number $\nu(G)$** | $\mathrm{char}(k) \neq 3$ (or triangle-free) / all $k$ | Every weight-$-2$ cocycle on a connected $\delta(G) \ge 2$ graph integrates linearly ($\mathrm{Sq} \equiv 0$) via an explicit trichotomy ($\mathrm{char}\neq 2,3$) and $\mathbb{F}_2$ direct sum; modular weight-$-2$ jumps arise as UCT $\mathrm{Tor}$ classes from $`H^3_{-2}(\mathbb{Z})`$ ($`P_4/\mathbb{F}_2`$, $`K_3/\mathbb{F}_3`$, `G5_m7` over $\mathbb{F}_3$, `G6_EhMg` over $\mathbb{F}_2$); in weight $-1$, $\mathrm{Sq} \equiv 0$ iff $`G \in \{K_2, K_3\}`$ ($\mathrm{char}\neq 3$ for $`K_3`$), with an explicit 2-entry $`K_3`$ witness carrying both mod-$3$ primary torsion and a rational order-$3$ Massey obstruction | [Paper 6](paper6/README.md) |
| **Higher Pirashvili splitting $`\delta_1`$, Heisenberg tail & STS / $`\mathbb{F}_2`$ obstructions** | $60 \in R^\times$ / $\mathbb{F}_p$ / $\mathbb{F}_3$ / $\mathbb{F}_2$ | Explicit degree-weighted antisymmetrizer $`\Pi_2`$ kills $`\delta_1(\mathfrak{g}, M) = 0`$ for every split $2$-step nilpotent $`\mathfrak{g}`$ and every module $M$ when $60 \in R^\times$; Petersen-graph flow kills $`\psi_T`$ on $`\mathfrak{f}_{n,2}/\mathbb{F}_5`$; $`H^1_{\mathrm{CE}}`$-cup + volume-form cocycle gives $`\delta_q^{\mathrm{triv}}(\mathfrak{h}_{2p-1} \oplus \mathbb{F}_p^{q-(2p-4)}, \mathbb{F}_p) \neq 0`$ for all $p$ and $q \ge 2p - 4$; STS $`S(2, 3, 6t+1)`$ ($3 \nmid t$) breaks $`\delta_0^{\mathrm{triv}}`$ over $`\mathbb{F}_3`$; over $`\mathbb{F}_2`$, $`\mathrm{rank}\,\delta_0^{\mathrm{triv}} = \lvert E_G\rvert`$ and $`\mathrm{rank}\,\delta_1^{\mathrm{triv}}(\mathfrak{n}_G)_{-5} = \#\{\text{induced } K_2 \sqcup K_1\}`$ | [Paper 7](paper7/README.md) |
| **Infinite ladders, $p$-ladder quivers, $`E_3`$ claw $2$-torsion & Milnor $`\varprojlim^1`$** | Over $`\mathbb{Z}`$, $R$, $`\mathbb{F}_p`$ | Boundary modes $4 \to 2 \to 0$ on $`L_N \to L_\infty^+ \to L_\infty`$; sharp $`M_8`$ toral-rigidity phase transition; $`e_{W_L}\Lambda_p e_{W_L} \cong \mathrm{Inc}_R([1,2]\times[1,L])`$ ($L \le p$) with rank-$3$ cutoff at $L=p+1$; $`\mathrm{SL}_2`$-invariant $`\mathbb{P}^1`$ cocycle, $`M_8 \neq Q_3`$ in $`E_3^{4,0}`$ ($0$ vs. $2$), and local parity functional $`\chi_C`$ giving $`E_3^{3,1}(\mathfrak{n}_{L_\infty}; \mathbb{Z})[2] \twoheadrightarrow \prod_{\mathbb{Z}\times\{0,1\}} \mathbb{Z}/2\mathbb{Z}`$; Mittag-Leffler, Milnor LES, $`\varprojlim^1(\mathbb{Z}, \times p) \neq 0`$, and adjoint restriction cokernel $4N-6$ with lag-$1$ stabilization | [Paper 8](paper8/README.md) |

---

## Quick Local Reproduction

All eight Lean 4 libraries have **zero external dependencies** (no Mathlib download) and compile from scratch with Lean `v4.36.0`. All Python verification scripts use only the Python 3 standard library (plus optional `python-flint` for integral Smith Normal Form / fast modular ranks in Papers 6–7).

### 1. Lean 4 Formal Verification & Axiom Audit

```bash
# Build all four libraries at once via the root Lake / Lean Reservoir workspace
lake build

# Or build, clean-room replay, and audit each paper independently:
# Paper 1 (GraphLie — 35 audited declarations)
cd paper1/lean
lake clean && lake build && lake env leanchecker --fresh GraphLie && lake env lean GraphLie/Verify.lean

# Paper 2 (GraphLeibniz — 31 audited declarations)
cd ../../paper2/lean
lake clean && lake build && lake env leanchecker --fresh GraphLeibniz && lake env lean GraphLeibniz/Verify.lean

# Paper 3 (GraphDeformations — 39 audited declarations)
cd ../../paper3/lean
lake clean && lake build && lake env leanchecker --fresh GraphDeformations && lake env lean GraphDeformations/Verify.lean

# Paper 4 (GraphIntegralForms — 40 audited declarations)
cd ../../paper4/lean
lake clean && lake build && lake env leanchecker --fresh GraphIntegralForms && lake env lean GraphIntegralForms/Verify.lean

# Paper 5 (Paper5Tier3Cert — 17 theorems)
cd ../../paper5/lean
lake clean && lake build && lake env leanchecker --fresh Paper5Tier3Cert

# Paper 6 (GraphDeform — 58 audited declarations)
cd ../../paper6/lean
lake clean && lake build && lake env leanchecker --fresh GraphDeform && lake env lean GraphDeform/Verify.lean

# Paper 7 (PirashviliSplit — 201 theorems; 18 headline Verify.lean prints)
cd ../../paper7/lean
lake clean && lake build && lake env leanchecker --fresh PirashviliSplit && lake env lean PirashviliSplit/Verify.lean

# Paper 8 (InfiniteLadders — 184 theorems; 48 headline Verify.lean prints)
cd ../../paper8/lean
lake clean && lake build && lake env leanchecker --fresh InfiniteLadders && lake env lean InfiniteLadders/Verify.lean
```

Every declaration across all eight libraries depends solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorryAx`, zero `Lean.ofReduceBool`, and zero custom axioms.

### 2. Exact Sparse Linear Algebra & SNF Cross-Checks (Python 3)

```bash
# Paper 1: All 208 graphs (|V| <= 6) and 52 graphs (|V| <= 5) over F_10007 and F_2
python3 paper1/scripts/verify_dimensions.py

# Paper 2: All 208 graphs (|V| <= 6), 52 graphs (|V| <= 5) full adjoint HL^2,
# plus C_5, C_6, C_7, and the 25-dim Petersen algebra n_P over F_10007 and F_2
python3 paper2/scripts/verify_cohomology.py

# Paper 3: All 208 graphs (|V| <= 6) over F_10007, F_2, F_3, F_5, F_7,
# complement duality, rigidity, modular anomalies, and dual pair P vs. L(K_5)
python3 paper3/scripts/verify_deformations.py

# Paper 4: Witness 1, unified {2K_2, P_4, C_4} & C_5 families, direct-sum lift,
# and exhaustive |V| <= 6 threshold dichotomy (208 graphs, 124/124 non-threshold separated)
python3 paper4/scripts/verify_integral_forms.py

# Paper 6: All 583 connected delta >= 2 graphs (3 <= |V| <= 7), 26 triangle-free graphs over F_3,
# UCT torsion census, modular non-liftable exhibits, and Theorem 3 dual functionals
python3 paper6/scripts/verify_deformations.py

# Paper 7: Pi_2 identity, Petersen flow, Heisenberg volume-form tail, STS S(2,3,7)/S(2,3,13),
# and 47/47 F_2 graphs (2 <= |V| <= 5) + 14/14 adjoint graphs (|V| <= 4)
python3 paper7/scripts/verify_pirashvili.py

# Paper 8: Ladders, M_8 vs Q_3 spectral parity, claw 2-torsion, p-ladder quiver,
# and adjoint weight-(-1) restriction tower L_2 -> ... -> L_5
python3 paper8/scripts/verify_infinite_ladders.py
```

---

## Citation

If you use these results or Lean 4 formalizations, you can use GitHub's **"Cite this repository"** button (`CITATION.cff`) or the BibTeX entries below:

```bibtex
@misc{Menet2026_VicinalPreorder,
  author        = {Menet, Julien},
  title         = {The Vicinal Preorder Dictionary for Dani--Mainkar Graph Lie Algebras: Derivations, Biderivations, and the Leger--Luks Tower},
  year          = {2026},
  month         = dec,
  eprint        = {2612.26226},
  archivePrefix = {arXiv},
  primaryClass  = {math.CO},
  url           = {https://arxiv.org/abs/2612.26226}
}

@misc{Menet2026_GraphLeibniz,
  author        = {Menet, Julien},
  title         = {Adjoint Leibniz Cohomology, Pirashvili Splitting, and Graded Deformations of Dani--Mainkar Graph Lie Algebras},
  year          = {2026},
  month         = dec,
  eprint        = {2612.33761},
  archivePrefix = {arXiv},
  primaryClass  = {math.CO},
  url           = {https://arxiv.org/abs/2612.33761}
}

@misc{Menet2026_GraphDeformations,
  author       = {Menet, Julien},
  title        = {Complement Duality, Rigidity, Exact Integrability, and Modular Anomalies in Deformations of Graph Lie Algebras},
  year         = {2026},
  month        = dec,
  doi          = {10.5281/zenodo.25474215},
  url          = {https://doi.org/10.5281/zenodo.25474215}
}

@misc{Menet2026_GraphIntegralForms,
  author       = {Menet, Julien},
  title        = {Flattening-SNF Rigidity, Integral Complement Duality, and Equal-Power Tensor Incomparability for Dani--Mainkar Graph Lie Lattices},
  year         = {2026},
  month        = dec,
  doi          = {10.5281/zenodo.25474364},
  url          = {https://doi.org/10.5281/zenodo.25474364}
}

@misc{Menet2026_Hypergraph3Lie,
  author       = {Menet, Julien},
  title        = {Balanced 2|2 Cut Obstructions, Shifted Borel--Iwasawa Rigidity, and All-Power Border-Restriction Dichotomies for 3-Uniform Hypergraph 3-Lie Lattices},
  year         = {2026},
  month        = dec,
  doi          = {10.5281/zenodo.25484413},
  url          = {https://doi.org/10.5281/zenodo.25484413}
}

@misc{Menet2026_FilteredDeformations,
  author       = {Menet, Julien},
  title        = {Filtered Lie Algebras, Higher Obstructions, and Modular Non-Liftable Deformations of Dani--Mainkar Graph Lie Algebras},
  year         = {2026},
  month        = dec,
  doi          = {10.5281/zenodo.25484661},
  url          = {https://doi.org/10.5281/zenodo.25484661}
}

@misc{Menet2026_PirashviliHigherSplitting,
  author       = {Menet, Julien},
  title        = {Universal Degree-1 Pirashvili Splitting for 2-Step Nilpotent Lie Algebras and Prime Obstructions on Heisenberg and Graph Algebras},
  year         = {2026},
  month        = dec,
  doi          = {10.5281/zenodo.25509815},
  url          = {https://doi.org/10.5281/zenodo.25509815}
}

@misc{Menet2027_InfiniteLadders,
  author       = {Menet, Julien},
  title        = {Nilpotent Spectral Geometry of Infinite Ladders},
  year         = {2027},
  month        = jan,
  doi          = {10.5281/zenodo.25888805},
  url          = {https://doi.org/10.5281/zenodo.25888805}
}
```

## License

- **Code** (Lean 4 formalizations and Python verification scripts): [MIT License](LICENSE)
- **Manuscripts** (LaTeX sources and compiled PDFs): [CC BY 4.0](LICENSE-MANUSCRIPTS.md)
