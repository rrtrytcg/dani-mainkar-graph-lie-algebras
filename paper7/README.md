# Paper 7 — Universal Degree-1 Pirashvili Splitting for 2-Step Nilpotent Lie Algebras and Prime Obstructions on Heisenberg and Graph Algebras

**Zenodo Concept DOI:** [`10.5281/zenodo.25509815`](https://doi.org/10.5281/zenodo.25509815) (latest Version 2.0 DOI: [`10.5281/zenodo.25895187`](https://doi.org/10.5281/zenodo.25895187))

Self-contained LaTeX manuscript, zero-dependency Lean 4.36.0 formalization (`PirashviliSplit`), and exact-arithmetic Python verification suite (`verify_pirashvili.py`) for Paper 7.

## Contents

- `paper/pirashvili_higher_splitting.tex` & `paper/pirashvili_higher_splitting.pdf` — Manuscript.
- `lean/` — Standalone zero-dependency Lean 4.36.0 library `PirashviliSplit` (zero Mathlib imports, zero `sorry`, zero `native_decide`, strict `[propext, Classical.choice, Quot.sound]` allowlist, 5 kernel replays across 4 distinct implementations):
  - `PirashviliSplit/Basic.lean` — Minimal `CommRing`, `RingInv60`, `CommField`, `ZMod p`, finite sums, `SimpleGraph`.
  - `PirashviliSplit/TextbookBridge.lean` — Contravariant textbook Lie algebra / module / `TwoStepSplit` bridge and coboundaries.
  - `PirashviliSplit/DegreeOneLift.lean` — Theorem 1 (`thm1_universal_degree_one_splitting`) + asymmetric non-vacuity check (`nonvacuity_P3_adjoint_Z7`).
  - `PirashviliSplit/CupAndHeisenberg.lean` — Theorem 2(i) (`thm2_cup_leibniz_anticomm`) and Theorem 2(ii) (`thm2_heisenberg_nonexact`, `heis_h3_Z2_nonexact`, `heis_h5_Z3_nonexact`, `heis_h9_Z5_nonexact`).
  - `PirashviliSplit/Witnesses.lean` — Theorem 3(i) (`thm3_linear_hypergraph_char3`, `thm3_fano_char3`, `thm3_sts13_char3`), Theorem 3(ii) (`thm3_f2_delta0_triv_edges`, `thm3_f2_delta1_triv_k2k1`), and Proposition 3.3 (`petersen_flow_div_three`).
  - `PirashviliSplit/Verify.lean` — `#print axioms` audit script.
- `scripts/verify_pirashvili.py` — Standalone exact rational/modular Python verification script (4 suites, zero floating-point arithmetic; `python-flint` accelerated with pure-stdlib fallback).
- `audit/` — 5-kernel vault receipt, Fact-or-Fiction claim ledger & specs, and referee audit logs.
- `arxiv_submission/` & `arxiv_submission.tar.gz` — Deterministic pure-ASCII arXiv submission bundle.

## Reproducibility

```bash
# 1. Exact Python verification (all 4 suites)
python scripts/verify_pirashvili.py

# 2. Lean 4 build & axiom audit
cd lean
lake build
lake env lean PirashviliSplit/Verify.lean

# 3. Compile manuscript
cd ../paper
tectonic -X compile pirashvili_higher_splitting.tex
```
