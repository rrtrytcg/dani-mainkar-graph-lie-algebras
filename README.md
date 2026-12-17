# Dani–Mainkar Graph Lie Algebras: Operator Theory, Cohomology, Deformations, Integral Forms & Lean 4 Formalizations

[![Verify Lean 4 Proofs & Python Cross-Checks](https://github.com/rrtrytcg/dani-mainkar-graph-lie-algebras/actions/workflows/verify.yml/badge.svg)](https://github.com/rrtrytcg/dani-mainkar-graph-lie-algebras/actions/workflows/verify.yml)
![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0_(zero--dependency)-1B365D)
![Audited Declarations](https://img.shields.io/badge/Audited_Declarations-145_(0_sorry)-1E6B7B)
![License](https://img.shields.io/badge/License-MIT_%2F_CC--BY--4.0-4A607A)
[![Interactive Article](https://img.shields.io/badge/Read_Online-Interactive_Article_%2B_Calculator-1E6B7B)](https://rrtrytcg.github.io/dani-mainkar-graph-lie-algebras/)

> **Read the interactive overview & live Graph Lie Algebra calculator:** [rrtrytcg.github.io/dani-mainkar-graph-lie-algebras](https://rrtrytcg.github.io/dani-mainkar-graph-lie-algebras/)

Research papers, self-contained **zero-dependency Lean 4.36.0** formalizations (no Mathlib required), and exact sparse linear algebra / integer Smith Normal Form verification scripts for $2$-step nilpotent **Dani–Mainkar graph Lie algebras** $`\mathfrak{n}_G = V_k \oplus E_k`$ and their integral lattices $`\mathfrak{n}_G(\mathbb{Z})`$ associated with finite simple graphs $G = (V, E)$.

All 145 top-level audited declarations across all four zero-`sorry` Lean 4 libraries (`GraphLie` [35] + `GraphLeibniz` [31] + `GraphDeformations` [39] + `GraphIntegralForms` [40]) are automatically built, clean-room kernel-replayed via `leanchecker --fresh`, and strictly axiom-audited on every commit via GitHub Actions (zero errors, zero warnings, zero `sorryAx`, zero `Lean.ofReduceBool`, zero custom axioms). See [**`definition_audit.md`**](definition_audit.md) for the side-by-side Lean-to-LaTeX audit of Papers 1–3, and Table 1 of [Paper 4](paper4/paper/graph_lie_integral_forms.pdf) for the explicit formalization scope of `GraphIntegralForms`.

---

## Papers in This Series

| # | Title | Read PDF | LaTeX | Lean 4 Library | Python Check |
|---|-------|----------|-------|----------------|--------------|
| **1** | **The Vicinal Preorder Dictionary for Dani–Mainkar Graph Lie Algebras:** *Derivations, Biderivations, and the Leger–Luks Tower* ([`arXiv:2612.26226`](https://arxiv.org/abs/2612.26226)) | [PDF](paper1/paper/graph_lie_vicinal_preorder.pdf) | [.tex](paper1/paper/graph_lie_vicinal_preorder.tex) | [`paper1/lean`](paper1/lean) (`GraphLie`, 35 audited declarations) | [`verify_dimensions.py`](paper1/scripts/verify_dimensions.py) |
| **2** | **Adjoint Leibniz Cohomology, Pirashvili Splitting, and Graded Deformations of Dani–Mainkar Graph Lie Algebras** | [PDF](paper2/paper/graph_leibniz_cohomology.pdf) | [.tex](paper2/paper/graph_leibniz_cohomology.tex) | [`paper2/lean`](paper2/lean) (`GraphLeibniz`, 31 audited declarations) | [`verify_cohomology.py`](paper2/scripts/verify_cohomology.py) |
| **3** | **Complement Duality, Rigidity, Exact Integrability, and Modular Anomalies in Deformations of Graph Lie Algebras** | [PDF](paper3/paper/graph_adjoint_deformations.pdf) | [.tex](paper3/paper/graph_adjoint_deformations.tex) | [`paper3/lean`](paper3/lean) (`GraphDeformations`, 39 audited declarations) | [`verify_deformations.py`](paper3/scripts/verify_deformations.py) |
| **4** | **Flattening-SNF Rigidity, Integral Complement Duality, and Equal-Power Tensor Incomparability for Dani–Mainkar Graph Lie Lattices** | [PDF](paper4/paper/graph_lie_integral_forms.pdf) | [.tex](paper4/paper/graph_lie_integral_forms.tex) | [`paper4/lean`](paper4/lean) (`GraphIntegralForms`, 40 audited declarations) | [`verify_integral_forms.py`](paper4/scripts/verify_integral_forms.py) |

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

---

## Quick Local Reproduction

All four Lean 4 libraries have **zero external dependencies** (no Mathlib download) and compile from scratch with Lean `v4.36.0`. All four Python scripts use only the Python 3 standard library.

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
```

Every declaration across all four `Verify.lean` files depends solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorryAx`, zero `Lean.ofReduceBool`, and zero custom axioms.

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
  author       = {Menet, Julien},
  title        = {Adjoint Leibniz Cohomology, Pirashvili Splitting, and Graded Deformations of Dani--Mainkar Graph Lie Algebras},
  year         = {2026},
  month        = dec,
  howpublished = {\url{https://github.com/rrtrytcg/dani-mainkar-graph-lie-algebras/tree/main/paper2}}
}

@misc{Menet2026_GraphDeformations,
  author       = {Menet, Julien},
  title        = {Complement Duality, Rigidity, Exact Integrability, and Modular Anomalies in Deformations of Graph Lie Algebras},
  year         = {2026},
  month        = dec,
  howpublished = {\url{https://github.com/rrtrytcg/dani-mainkar-graph-lie-algebras/tree/main/paper3}}
}

@misc{Menet2026_GraphIntegralForms,
  author       = {Menet, Julien},
  title        = {Flattening-SNF Rigidity, Integral Complement Duality, and Equal-Power Tensor Incomparability for Dani--Mainkar Graph Lie Lattices},
  year         = {2026},
  month        = dec,
  howpublished = {\url{https://github.com/rrtrytcg/dani-mainkar-graph-lie-algebras/tree/main/paper4}}
}
```

## License

- **Code** (Lean 4 formalizations and Python verification scripts): [MIT License](LICENSE)
- **Manuscripts** (LaTeX sources and compiled PDFs): [CC BY 4.0](LICENSE-MANUSCRIPTS.md)
