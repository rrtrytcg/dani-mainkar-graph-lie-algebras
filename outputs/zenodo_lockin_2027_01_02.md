# Zenodo & GitHub Release Lock-In Receipt (`2027-01-02`)

Status: **Published and REST-API verified (`200 OK` on both Concept DOI and Version DOI, `302` redirects verified on `doi.org`, exact byte & MD5/SHA-256 parity across all 3 uploaded Zenodo files).**

## Summary Table

| Item | Status | Record URL | Concept DOI | Version DOI | Files (Bytes) | SHA-256 |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **Paper 8** | **Published (`200 OK`, `302` redirect)** | https://zenodo.org/records/25888806 | `10.5281/zenodo.25888805` | `10.5281/zenodo.25888806` | `nilpotent_spectral_geometry_infinite_ladders.pdf` (`249154`)<br>`paper8_arxiv_submission.tar.gz` (`90743`)<br>`SHA256SUMS.txt` (`212`) | `f308e6d419447bccf4c96a887c7e60e80a8f01e976eb279e713cdadf57bd8d43`<br>`cd5c608b3d4669edaaf30a0991f189fa3be0e78497846f69cb6c95b52aa1b82c`<br>`33f25836aef03b68bf046d285f4fa6c9660ce527909a71491ead67024065f8c3` |

## Verification Details
- **Zenodo REST API & `doi.org`:** `200 OK` on both `https://zenodo.org/api/records/25888806` and `https://zenodo.org/api/records/25888805`; non-redirecting `HEAD` checks returned `302 -> https://zenodo.org/doi/10.5281/zenodo.25888805` and `302 -> https://zenodo.org/doi/10.5281/zenodo.25888806`.
- **Lean 4 & Audit Parity:** `InfiniteLadders` (184 theorems, 48 headline `Verify.lean` prints, strict `[propext, Classical.choice, Quot.sound]` allowlist, 5 kernel replays across 4 distinct implementations: `leanchecker`, `nanoda_bin`, `con-leche`, `con-ron`), `verify_infinite_ladders.py` (4/4 expanded suites, stdlib only, zero floats), `HUMANIZER-1.2` (exit `0`, 0 findings, 13-page build visually verified).
- **Bundle Hygiene:** Deterministic `mtime=0`, LF-normalized `paper8_arxiv_submission.tar.gz` with `\pdfoutput=1` on line 1, zero `.lake/`, `lake-manifest.json`, `__pycache__/`, `scratch/`, or host paths; isolated temp-dir replay PASS.
