# Zenodo & GitHub Release Lock-In Receipt (`2026-12-22`)

Status: **Published and REST-API verified (`200 OK` on both Concept DOI and Version DOI, `302` redirects verified on `doi.org`, exact byte & MD5/SHA-256 parity across all 3 uploaded Zenodo files; GitHub Release `v1.4.0` live with 15 assets on CI-green commit `7c267a4`).**

## Summary Table

| Item | Status | Record URL | Concept DOI | Version DOI | Files (Bytes) | SHA-256 |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **Paper 7** | **Published (`200 OK`, `302` redirect)** | https://zenodo.org/records/25509816 | `10.5281/zenodo.25509815` | `10.5281/zenodo.25509816` | `pirashvili_higher_splitting.pdf` (`250791`)<br>`paper7_arxiv_submission.tar.gz` (`91358`)<br>`SHA256SUMS.txt` (`197`) | `15a6ea285c8ff651ea21af7a8bb9284dd10ee405a8c7560d2f0a4f2ac5aecb6c`<br>`c7b9e54888838c57ceaa55acbd89224e0d261f3938205bf51015206361c536a3`<br>`1a34466b8c19d52fa105a13be91a316c072fb70328cb0e51499778fe35ea70bc` |

## Additional Release & Verification Details
- **GitHub Release (`v1.4.0`):** https://github.com/rrtrytcg/dani-mainkar-graph-lie-algebras/releases/tag/v1.4.0 (tag `v1.4.0` frozen on `7c267a4`; Linux CI run `50944831016` 100% green across all 4 jobs; 15 assets: Papers 1–7 PDFs, Papers 1–7 `arxiv_submission.tar.gz` bundles, and `RELEASE_SHA256SUMS.txt`).
- **Zenodo Verification:** REST API checks returned `200 OK` on both `https://zenodo.org/api/records/25509816` and `https://zenodo.org/api/records/25509815`; non-redirecting `HEAD` checks returned `302 -> https://zenodo.org/doi/10.5281/zenodo.25509815` and `302 -> https://zenodo.org/doi/10.5281/zenodo.25509816`.
- **Lean 4 & Audit Parity:** `PirashviliSplit` (201 theorems, 18 headline `Verify.lean` prints, strict `[propext, Classical.choice, Quot.sound]` allowlist, 5 kernel replays across 4 distinct implementations: `leanchecker`, `nanoda_bin`, `con-leche`, `con-ron`), `verify_pirashvili.py` (4/4 suites), `HUMANIZER-1.1` (exit `0`, 0 findings), `FACT-OR-FICTION-1.0 --lane fast` (`FAST_LANE_PASS`, 6/6 claims aligned).
- **Bundle Hygiene:** Zero `.lake/`, `lake-manifest.json`, `__pycache__/`, `scratch/`, or host paths inside `paper7_arxiv_submission.tar.gz`.
- **Security Reminder:** Revoke Zenodo token `572244` if not already revoked (partially exposed in a PowerShell `ParserError` message earlier in the session).
