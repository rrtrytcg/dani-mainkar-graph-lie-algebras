# Paper 5 — Balanced 2|2 Cut Obstructions, Shifted Borel-Iwasawa Rigidity, and All-Power Border-Restriction Dichotomies for 3-Uniform Hypergraph 3-Lie Lattices

Zenodo Concept DOI: [`10.5281/zenodo.25484413`](https://doi.org/10.5281/zenodo.25484413) (Version 2.0: [`10.5281/zenodo.25894500`](https://doi.org/10.5281/zenodo.25894500); Version 1: [`10.5281/zenodo.25484414`](https://doi.org/10.5281/zenodo.25484414))

Built Day-1 MESHUGAH with zero-dependency Lean 4.36.0 multi-kernel certificates and `FACT-OR-FICTION-1.0` semantic boundary auditing from inception.

## Layout

- `paper/hypergraph_3lie_zforms.tex` & `paper/hypergraph_3lie_zforms.pdf`: Draft One manuscript (pure ASCII, 0-warning Tectonic build).
- `lean/Paper5Tier3Cert.lean`: Zero-dependency Lean 4.36.0 certificates (17 theorems, observed axiom `propext` only, 0 `sorry`, 0 `native_decide`).
- `audit/vault_5kernel_receipt.json`: `MULTI-KERNEL-VAULT-1.0` receipt (`lean 4.36.0`, `leanchecker --fresh`, `nanoda_bin`, `con-leche`, `con-ron`, `leanchecker-paranoid`).
- `audit/claims_spec.json`, `audit/citation_anchors.json`, `audit/fof_draft1_manifest.json`: `FACT-OR-FICTION-1.0` Day-1 boundary lock and audit receipts.

## Reproducing Verification

```powershell
# 1. Build Paper 5 PDF
tectonic -X compile paper5/paper/hypergraph_3lie_zforms.tex

# 2. Run 5-kernel Lean 4.36.0 audit
python "$env:USERPROFILE\.gemini\config\skills\exact-tensor-lean-cert\scripts\check_paranoid.py" `
  --lake-dir paper5/lean --module Paper5Tier3Cert --paranoid --require-external

# 3. Run FACT-OR-FICTION-1.0 audit
python "$env:USERPROFILE\.gemini\config\skills\fact-or-fiction\fact_or_fiction.py" `
  --lane full --tex paper5/paper/hypergraph_3lie_zforms.tex `
  --lake-dir paper5/lean --module Paper5Tier3Cert `
  --claims-spec paper5/audit/claims_spec.json `
  --citations paper5/audit/citation_anchors.json
```
