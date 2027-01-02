# Paper 6 — Filtered Lie Algebras, Higher Obstructions, and Modular Non-Liftable Deformations of Dani–Mainkar Graph Lie Algebras

Zenodo Concept DOI: [`10.5281/zenodo.25484661`](https://doi.org/10.5281/zenodo.25484661) (Version 2.0: [`10.5281/zenodo.25894355`](https://doi.org/10.5281/zenodo.25894355); Version 1: [`10.5281/zenodo.25484662`](https://doi.org/10.5281/zenodo.25484662))

## Layout

- `paper/graph_lie_filtered_deformations.tex` & `paper/graph_lie_filtered_deformations.pdf`: Full manuscript (pure ASCII, 0-warning build).
- `lean/GraphDeform/` (`GraphDeform` library, Lean 4.36.0, zero Mathlib): 58 audited declarations (`GraphDeform/Verify.lean`), zero `sorry`, zero `native_decide`, strict 3-axiom allowlist (`propext`, `Classical.choice`, `Quot.sound`), independently replayed across five kernels (`leanchecker --fresh`, `leanchecker-paranoid --fresh`, `nanoda_bin`, `con-leche`, `con-ron`).
- `scripts/verify_deformations.py`: Exact verification across all 583 connected $\delta(G) \ge 2$ graphs ($3 \le \lvert V\rvert \le 7$), all 26 triangle-free $\delta(G) \ge 2$ graphs over $\mathbb{F}_3$, integral UCT torsion census ($2 \le \lvert V\rvert \le 5$ plus `G6_EhMg`), and explicit modular/Massey exhibits ($P_4/\mathbb{F}_2$, $K_3/\mathbb{F}_3$, $K_4/\mathbb{F}_3$, `G5_m7_23333`$/\mathbb{F}_3$, `G6_EhMg`$/\mathbb{F}_2$).

## Quick Local Reproduction

```bash
# Lean 4.36.0 build, clean-room replay, and axiom audit (58 declarations)
cd paper6/lean
lake clean && lake build && lake env leanchecker --fresh GraphDeform && lake env lean GraphDeform/Verify.lean

# Exact Python verification (standard library + optional python-flint for integral SNF)
cd ../..
python3 paper6/scripts/verify_deformations.py
```
