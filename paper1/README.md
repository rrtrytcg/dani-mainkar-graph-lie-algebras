# Paper 1: The Vicinal Preorder Dictionary for Dani–Mainkar Graph Lie Algebras

**Derivations, Biderivations, and the Leger–Luks Tower**  
*Julien Menet (December 2026)*

- **Read PDF:** [`paper/graph_lie_vicinal_preorder.pdf`](paper/graph_lie_vicinal_preorder.pdf)
- **LaTeX Source:** [`paper/graph_lie_vicinal_preorder.tex`](paper/graph_lie_vicinal_preorder.tex)
- **Lean 4.36.0 Library (`GraphLie`):** [`lean/`](lean/) — zero external dependencies, 35 audited theorems
- **Python Cross-Check:** [`scripts/verify_dimensions.py`](scripts/verify_dimensions.py) — zero external dependencies

## Summary of Main Results
- **Derivations & Vicinal Preorder (arbitrary field $k$):** Characteristic-free recovery of $\operatorname{Der}(\mathfrak{n}_G) \cong \operatorname{Inc}_k(V, \preceq_G)_{\mathrm{Lie}} \ltimes \operatorname{Hom}_k(V_k, E_k)$ organized by $w \preceq_G u \iff N_G(w) \subseteq N_G[u]$.
- **Basis-Free Parabolicity & Threshold Graphs (arbitrary field $k$):** $\operatorname{Der}_0(\mathfrak{n}_G)$ is a parabolic subalgebra of $\mathfrak{gl}(V_k)$ (contains a split Borel subalgebra in *some* basis of $V_k$) if and only if $G$ is a threshold graph (no induced $P_4, C_4, 2K_2$).
- **Biderivations & Antichain Rigidity:** Full block characterization $\dim_k \operatorname{Bider}(\mathfrak{n}_G) = \sum_{w \in V} |U_G(w)|^2 + |V|^2|E|$ over any field $k$; for $\operatorname{char}(k) \neq 2$, every skew-symmetric biderivation maps into $[\mathfrak{n}_G, \mathfrak{n}_G]$ iff $(V, \preceq_G)$ is an antichain (e.g., girth $\ge 5$, $\delta \ge 2$).
- **Leger–Luks Tower & Connectivity ($\operatorname{char}(k) \neq 2$):** $\operatorname{GDer}(\mathfrak{n}_G) = \operatorname{QDer}(\mathfrak{n}_G)$, $\operatorname{QCent}(\mathfrak{n}_G) = \operatorname{Comm}(\mathfrak{n}_G)$, and for graphs without isolated vertices, $G$ is connected iff $\mathfrak{n}_G$ has small centroid iff every linear commuting map is standard.

## Verify Locally

```bash
cd lean
lake clean && lake build && lake env lean GraphLie/Verify.lean

cd ../scripts
python3 verify_dimensions.py
```
