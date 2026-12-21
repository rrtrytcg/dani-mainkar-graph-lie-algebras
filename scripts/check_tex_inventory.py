"""Standalone TeX label / ref / cite / LF-digest inventory checker (stdlib only).

Modeled on elliotglazer/peano-proofs `research/bsd-rank/check.py` (L56-L110).
Strips unescaped `%` comments, pins LF-normalized SHA-256 digests of every
active manuscript (`.tex` and paired `.pdf` when present), records every
`\\label{...}` and `\\bibitem{...}` line number, and asserts exact `Counter`
equality between `uses.tsv` and regex-parsed `\\ref`/`\\eqref`/`\\autoref`/
`\\cref`/`\\Cref`/`\\cite` calls.

Usage:
    python -E -B -X utf8 scripts/check_tex_inventory.py --generate
    python -E -B -X utf8 scripts/check_tex_inventory.py --update
    python -E -B -X utf8 scripts/check_tex_inventory.py
    python -E -B -X utf8 scripts/check_tex_inventory.py --self-test
"""

from __future__ import annotations

import argparse
import csv
import re
import subprocess
import sys
import tempfile
from bisect import bisect_right
from collections import Counter
from hashlib import sha256
from pathlib import Path

# Reuse pdf-humanizer's tex_ast.py verbatim masker & comment splitter when available;
# fall back to identical stdlib logic so CI stays zero-dependency.
_TEX_AST_CANDIDATES = [
    Path(__file__).resolve().parent,
    Path.home() / ".gemini" / "config" / "skills" / "pdf-humanizer" / "scripts",
]
for _cand in _TEX_AST_CANDIDATES:
    if (_cand / "tex_ast.py").is_file() and str(_cand) not in sys.path:
        sys.path.insert(0, str(_cand))
try:
    from tex_ast import mask_verbatim_spans, strip_line_comment  # type: ignore[import-not-found]
except ImportError:
    def mask_verbatim_spans(text: str) -> str:
        """Mask verbatim environments and \\verb<c>...<c> with same-length spaces preserving newlines."""
        def _blank(m: re.Match[str]) -> str:
            return "".join("\n" if ch == "\n" else " " for ch in m.group(0))

        env_re = re.compile(
            r"\\begin\{(verbatim\*?|lstlisting|minted)\}(?:\[[^\]]*\])?(?:\{[^{}]*\})?.*?\\end\{\1\}",
            re.DOTALL,
        )
        masked = env_re.sub(_blank, text)
        verb_re = re.compile(r"\\verb\*?([^a-zA-Z\s])[^\n]*?\1")
        return verb_re.sub(_blank, masked)

    def strip_line_comment(line: str) -> tuple[str, str]:
        """Split a TeX line into (code_without_comment, comment_text), handling \\% and \\\\%."""
        i = 0
        n = len(line)
        while i < n:
            if line[i] == "%":
                bs = 0
                j = i - 1
                while j >= 0 and line[j] == "\\":
                    bs += 1
                    j -= 1
                if bs % 2 == 0:
                    return line[:i], line[i + 1 :]
            i += 1
        return line, ""

if not __debug__:
    raise RuntimeError("Run without optimization (-O). The checks use assert.")

ROOT = Path(__file__).resolve().parents[1]
INV_DIR = ROOT / "docs" / "tex_inventory"

# Active manuscripts across Papers 1-6 + companion notes.
DEFAULT_PAPERS = [
    ("P1-paper", "paper1/paper/graph_lie_vicinal_preorder.tex"),
    ("P1-arxiv", "paper1/arxiv_submission/graph_lie_vicinal_preorder.tex"),
    ("P2-paper", "paper2/paper/graph_leibniz_cohomology.tex"),
    ("P2-arxiv", "paper2/arxiv_submission/graph_leibniz_cohomology.tex"),
    ("P3-paper", "paper3/paper/graph_adjoint_deformations.tex"),
    ("P3-arxiv", "paper3/arxiv_submission/graph_adjoint_deformations.tex"),
    ("P4-paper", "paper4/paper/graph_lie_integral_forms.tex"),
    ("P4-arxiv", "paper4/arxiv_submission/graph_lie_integral_forms.tex"),
    ("P5-paper", "paper5/paper/hypergraph_3lie_zforms.tex"),
    ("P5-arxiv", "paper5/arxiv_submission/hypergraph_3lie_zforms.tex"),
    ("P6-paper", "paper6/paper/graph_lie_filtered_deformations.tex"),
    ("P6-arxiv", "paper6/arxiv_submission/graph_lie_filtered_deformations.tex"),
    ("NOTE-plucker", "outputs/plucker_qder_note/plucker_qder_note.tex"),
    ("NOTE-mirrors", "outputs/mirrors_note/mirrors_lie_note.tex"),
]

LABEL_RE = re.compile(r"\\label\{([^{}]+)\}")
BIBITEM_RE = re.compile(r"\\bibitem(?:\[[^\]]*\])?\{([^{}]+)\}")
REF_RE = re.compile(r"\\(ref|eqref|autoref|[Cc]ref|cite|citet|citep)\*?(?:\[[^\]]*\])?\{([^{}]+)\}")


def sha256_lf(data: bytes) -> str:
    return sha256(data.replace(b"\r\n", b"\n")).hexdigest()


def strip_comments(tex: str) -> str:
    """Mask verbatim/lstlisting/minted/\\verb spans FIRST, then strip TeX comments preserving line count."""
    masked = mask_verbatim_spans(tex)
    out_lines = [strip_line_comment(line)[0] for line in masked.split("\n")]
    return "\n".join(out_lines)


def scan_tex(paper_id: str, rel_path: str, text_raw: str) -> tuple[list[dict], list[dict], list[dict], list[str]]:
    clean = strip_comments(text_raw.replace("\r\n", "\n"))
    line_starts = [m.start() for m in re.finditer("^", clean, re.MULTILINE)]

    def line_of(offset: int) -> int:
        return bisect_right(line_starts, offset)

    labels: list[dict] = []
    seen_labels: dict[str, int] = {}
    issues: list[str] = []
    for m in LABEL_RE.finditer(clean):
        lbl = m.group(1).strip()
        ln = line_of(m.start())
        if lbl in seen_labels:
            issues.append(f"{paper_id}: duplicate \\label{{{lbl}}} at lines {seen_labels[lbl]} and {ln}")
        else:
            seen_labels[lbl] = ln
            labels.append({"paper": paper_id, "line": str(ln), "label": lbl})

    bibs: list[dict] = []
    seen_bibs: dict[str, int] = {}
    for m in BIBITEM_RE.finditer(clean):
        key = m.group(1).strip()
        ln = line_of(m.start())
        if key in seen_bibs:
            issues.append(f"{paper_id}: duplicate \\bibitem{{{key}}} at lines {seen_bibs[key]} and {ln}")
        else:
            seen_bibs[key] = ln
            bibs.append({"paper": paper_id, "line": str(ln), "key": key})

    uses: list[dict] = []
    for m in REF_RE.finditer(clean):
        kind = m.group(1)
        ln = line_of(m.start())
        is_cite = kind.startswith("cite")
        for raw in m.group(2).split(","):
            name = raw.strip()
            if not name:
                continue
            target_label = ("bib:" + name) if is_cite else name
            if is_cite:
                target_line = seen_bibs.get(name)
            else:
                target_line = seen_labels.get(name)
            if target_line is None:
                issues.append(f"{paper_id}:{ln}: dangling \\{kind}{{{name}}}")
            uses.append(
                {
                    "paper": paper_id,
                    "line": str(ln),
                    "kind": kind,
                    "label": target_label,
                    "target_line": str(target_line) if target_line is not None else "",
                }
            )
    return labels, bibs, uses, issues


def write_tsv(path: Path, fieldnames: list[str], rows: list[dict]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", encoding="utf-8", newline="\n") as fh:
        writer = csv.DictWriter(fh, fieldnames=fieldnames, delimiter="\t", lineterminator="\n", quoting=csv.QUOTE_NONE, escapechar="\\")
        writer.writeheader()
        writer.writerows(rows)


def read_tsv(path: Path) -> list[dict]:
    with path.open("r", encoding="utf-8", newline="") as fh:
        return list(csv.DictReader(fh, delimiter="\t", quoting=csv.QUOTE_NONE))


def git_tracked_files(root: Path) -> set[str]:
    try:
        proc = subprocess.run(
            ["git", "ls-files"],
            check=False,
            cwd=root,
            capture_output=True,
            text=True,
        )
        if proc.returncode == 0:
            return {line.strip().replace("\\", "/") for line in proc.stdout.splitlines() if line.strip()}
    except OSError:
        pass
    return set()


def build_inventory(root: Path, inv_dir: Path, papers: list[tuple[str, str]]) -> tuple[int, int, int, list[str]]:
    paper_rows: list[dict] = []
    all_labels: list[dict] = []
    all_bibs: list[dict] = []
    all_uses: list[dict] = []
    all_issues: list[str] = []
    tracked_set = git_tracked_files(root)

    for pid, rel in papers:
        tex_path = root / rel
        if not tex_path.is_file():
            all_issues.append(f"{pid}: missing file {rel}")
            continue
        raw_bytes = tex_path.read_bytes()
        pdf_path = tex_path.with_suffix(".pdf")
        pdf_rel = pdf_path.relative_to(root).as_posix()
        pdf_sha = sha256_lf(pdf_path.read_bytes()) if pdf_path.is_file() else ""
        is_tracked = rel.replace("\\", "/") in tracked_set
        pdf_tracked = is_tracked and (pdf_rel in tracked_set)
        text_raw = raw_bytes.decode("utf-8")
        labels, bibs, uses, issues = scan_tex(pid, rel, text_raw)
        paper_rows.append(
            {
                "id": pid,
                "path": rel,
                "tracked": "true" if is_tracked else "false",
                "pdf_tracked": "true" if pdf_tracked else "false",
                "lines": str(len(text_raw.replace("\r\n", "\n").splitlines())),
                "labels": str(len(labels)),
                "bibitems": str(len(bibs)),
                "uses": str(len(uses)),
                "tex_sha256_lf": sha256_lf(raw_bytes),
                "pdf_sha256": pdf_sha,
            }
        )
        all_labels.extend(labels)
        all_bibs.extend(bibs)
        all_uses.extend(uses)
        all_issues.extend(issues)

    write_tsv(
        inv_dir / "papers.tsv",
        ["id", "path", "tracked", "pdf_tracked", "lines", "labels", "bibitems", "uses", "tex_sha256_lf", "pdf_sha256"],
        paper_rows,
    )
    write_tsv(inv_dir / "locations.tsv", ["paper", "line", "label"], all_labels)
    write_tsv(inv_dir / "bibliography.tsv", ["paper", "line", "key"], all_bibs)
    write_tsv(inv_dir / "uses.tsv", ["paper", "line", "kind", "label", "target_line"], all_uses)
    return len(paper_rows), len(all_labels), len(all_uses), all_issues


def verify_inventory(root: Path, inv_dir: Path, ci_only: bool = False) -> tuple[int, int, int, int]:
    all_papers = read_tsv(inv_dir / "papers.tsv")
    papers = [r for r in all_papers if (r.get("tracked") == "true" if ci_only else True)]
    if ci_only:
        assert papers, "No tracked papers found in papers.tsv for --ci mode"
    selected_ids = {r["id"] for r in papers}
    text_by_paper: dict[str, list[str]] = {}
    raw_by_paper: dict[str, str] = {}
    for row in papers:
        pid, rel = row["id"], row["path"]
        tex_path = root / rel
        assert tex_path.is_file(), f"Missing TeX file: {rel}"
        raw_bytes = tex_path.read_bytes()
        assert sha256_lf(raw_bytes) == row["tex_sha256_lf"], f"TeX LF SHA-256 mismatch for {pid} ({rel})"
        pdf_path = tex_path.with_suffix(".pdf")
        check_pdf = bool(row["pdf_sha256"]) and (row.get("pdf_tracked") == "true" if ci_only else True)
        if check_pdf:
            assert pdf_path.is_file(), f"Missing paired PDF for {pid}"
            assert sha256_lf(pdf_path.read_bytes()) == row["pdf_sha256"], f"PDF SHA-256 mismatch for {pid}"
        raw = raw_bytes.decode("utf-8").replace("\r\n", "\n")
        clean = strip_comments(raw)
        raw_by_paper[pid] = clean
        text_by_paper[pid] = clean.splitlines()

    def line_at(pid: str, line_no: str) -> str:
        idx = int(line_no)
        assert 1 <= idx <= len(text_by_paper[pid]), f"{pid}: line {idx} out of bounds"
        return text_by_paper[pid][idx - 1]

    loc: dict[tuple[str, str], str] = {}
    for row in read_tsv(inv_dir / "locations.tsv"):
        pid, ln, lbl = row["paper"], row["line"], row["label"]
        if pid not in selected_ids:
            continue
        assert f"\\label{{{lbl}}}" in line_at(pid, ln), f"{pid}:{ln}: missing \\label{{{lbl}}}"
        assert (pid, lbl) not in loc, f"{pid}: duplicate label {lbl}"
        loc[(pid, lbl)] = ln

    bib_count = 0
    for row in read_tsv(inv_dir / "bibliography.tsv"):
        pid, ln, key = row["paper"], row["line"], row["key"]
        if pid not in selected_ids:
            continue
        line_txt = line_at(pid, ln)
        assert "\\bibitem" in line_txt and f"{{{key}}}" in line_txt, f"{pid}:{ln}: missing \\bibitem{{{key}}}"
        assert (pid, "bib:" + key) not in loc, f"{pid}: duplicate bibitem {key}"
        loc[(pid, "bib:" + key)] = ln
        bib_count += 1

    recorded_uses = Counter()
    for row in read_tsv(inv_dir / "uses.tsv"):
        pid, ln, kind, lbl, target_line = row["paper"], row["line"], row["kind"], row["label"], row["target_line"]
        if pid not in selected_ids:
            continue
        assert (pid, lbl) in loc, f"{pid}:{ln}: dangling target {lbl}"
        assert loc[(pid, lbl)] == target_line, f"{pid}:{ln}: target line drift for {lbl}: {target_line} != {loc[(pid, lbl)]}"
        recorded_uses[(pid, ln, kind, lbl)] += 1

    actual_uses = Counter()
    for pid, clean in raw_by_paper.items():
        starts = [m.start() for m in re.finditer("^", clean, re.MULTILINE)]
        for m in REF_RE.finditer(clean):
            ln = str(bisect_right(starts, m.start()))
            kind = m.group(1)
            prefix = "bib:" if kind.startswith("cite") else ""
            for raw_item in m.group(2).split(","):
                name = raw_item.strip()
                if name:
                    actual_uses[(pid, ln, kind, prefix + name)] += 1

    assert actual_uses == recorded_uses, (
        f"uses.tsv mismatch: extra={dict((recorded_uses - actual_uses).most_common(5))} "
        f"missing={dict((actual_uses - recorded_uses).most_common(5))}"
    )
    return len(papers), len(loc) - bib_count, bib_count, sum(recorded_uses.values())


def run_self_test() -> None:
    sample = (
        "\\documentclass{article}\n"
        "\\begin{document}\n"
        "\\section{Intro}\\label{sec:intro}\n"
        "See Section~\\ref{sec:intro} and \\cite{Foo2026}.\n"
        "% \\ref{ghost:commented}\n"
        "\\begin{thebibliography}{1}\n"
        "\\bibitem{Foo2026} Example.\n"
        "\\end{thebibliography}\n"
        "\\end{document}\n"
    )
    with tempfile.TemporaryDirectory() as tmp:
        troot = Path(tmp)
        inv = troot / "inv"
        doc = troot / "demo.tex"
        doc.write_text(sample, encoding="utf-8", newline="\n")
        _, _, _, issues = build_inventory(troot, inv, [("DEMO", "demo.tex")])
        assert not issues, issues
        assert verify_inventory(troot, inv) == (1, 1, 1, 2)

        def expect_fail(desc: str, mutate) -> None:
            with tempfile.TemporaryDirectory() as t2:
                r2 = Path(t2)
                i2 = r2 / "inv"
                (r2 / "demo.tex").write_text(sample, encoding="utf-8", newline="\n")
                build_inventory(r2, i2, [("DEMO", "demo.tex")])
                mutate(r2, i2)
                try:
                    verify_inventory(r2, i2)
                except AssertionError:
                    return
                raise RuntimeError(f"Self-test failed to reject: {desc}")

        # Mutant 1: corrupted LF digest / text edit
        expect_fail("modified TeX", lambda r, _: (r / "demo.tex").write_text(sample + "\n% x\n", encoding="utf-8"))
        # Mutant 2: shifted line number in locations.tsv
        expect_fail(
            "shifted label line",
            lambda _, i: (i / "locations.tsv").write_text(
                (i / "locations.tsv").read_text(encoding="utf-8").replace("\t3\tsec:intro", "\t2\tsec:intro"),
                encoding="utf-8",
            ),
        )
        # Mutant 3: dangling ref in uses.tsv
        expect_fail(
            "dangling reference",
            lambda _, i: (i / "uses.tsv").write_text(
                (i / "uses.tsv").read_text(encoding="utf-8") + "DEMO\t4\tref\tsec:missing\t3\n",
                encoding="utf-8",
            ),
        )
        # Mutant 4: duplicate label caught during build_inventory
        _, _, _, dup_issues = scan_tex("DEMO", "demo.tex", sample.replace("\\bibitem{Foo2026}", "\\label{sec:intro}\\bibitem{Foo2026}"))
        assert any("duplicate \\label{sec:intro}" in msg for msg in dup_issues)
        # Mutant 5: dangling ref caught during build_inventory
        _, _, _, dang_issues = scan_tex("DEMO", "demo.tex", sample.replace("\\ref{sec:intro}", "\\ref{sec:nope}"))
        assert any("dangling \\ref{sec:nope}" in msg for msg in dang_issues)
        # Positive control 6: literal %, \label, and \ref inside \verb|...| and lstlisting
        # MUST NOT trigger false positives, and \\% must still strip the trailing comment.
        verb_sample = (
            "\\documentclass{article}\n"
            "\\begin{document}\n"
            "\\section{Intro}\\label{sec:intro}\n"
            "Code \\verb|100% \\ref{fake:verb}| and Section~\\ref{sec:intro}.\\\\% \\ref{fake:comment}\n"
            "\\begin{lstlisting}\n"
            "% comment \\label{fake:lst} \\ref{fake:lst}\n"
            "\\end{lstlisting}\n"
            "\\begin{thebibliography}{1}\n"
            "\\bibitem{Foo2026} Example.\n"
            "\\end{thebibliography}\n"
            "\\end{document}\n"
        )
        v_labels, v_bibs, v_uses, v_issues = scan_tex("DEMO", "demo.tex", verb_sample)
        assert not v_issues, v_issues
        assert len(v_labels) == 1 and len(v_bibs) == 1 and len(v_uses) == 1
    print("PASS  TeX inventory self-test rejected all 5 negative controls and passed verbatim/% control.")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--update",
        "--generate",
        "--write",
        dest="update",
        action="store_true",
        help="scan active manuscripts and regenerate docs/tex_inventory/*.tsv",
    )
    mode.add_argument("--self-test", action="store_true", help="run negative-control self-tests in a temp directory")
    parser.add_argument("--ci", action="store_true", help="verify only git-tracked manuscripts and PDFs (for CI)")
    parser.add_argument("--allow-issues", action="store_true", help="with --update/--generate, exit 0 even if dangling refs are reported")
    args = parser.parse_args(argv)

    if args.self_test:
        run_self_test()
        return 0
    if args.update:
        npapers, nlabels, nuses, issues = build_inventory(ROOT, INV_DIR, DEFAULT_PAPERS)
        print(f"Wrote {INV_DIR.relative_to(ROOT)}: {npapers} papers, {nlabels} labels, {nuses} ref/cite uses.")
        if issues:
            print(f"FOUND {len(issues)} issue(s):")
            for item in issues:
                print("  -", item)
            return 0 if args.allow_issues else 1
        print("Zero duplicate labels, zero duplicate bibitems, zero dangling refs/cites.")
        return 0

    npapers, nlabels, nbibs, nuses = verify_inventory(ROOT, INV_DIR, ci_only=args.ci)
    scope = "tracked CI" if args.ci else "all"
    print(f"PASS  [{scope}] {npapers} papers, {nlabels} labels, {nbibs} bibitems, {nuses} verified ref/cite uses.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
