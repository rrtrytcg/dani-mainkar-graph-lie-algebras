#!/usr/bin/env python3
"""Strict Lean 4 `#print axioms` auditor for GitHub Actions.

Reads the combined stdout/stderr of `lake env lean <Lib>/Verify.lean` from stdin,
echoes it verbatim, and fails unless:
  1. Exactly `expected_count` declarations are printed,
  2. Every axiom used is strictly within {propext, Classical.choice, Quot.sound}
     (blocking sorryAx, Lean.ofReduceBool, Lean.trustCompiler, and custom axioms),
  3. No errors, warnings, or unparsed lines appear.
"""

import re
import sys

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ENTRY_RE = re.compile(
    r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$"
)


def main() -> int:
    if len(sys.argv) != 2:
        sys.stderr.write("Usage: audit_axioms.py <expected_declaration_count>\n")
        return 2
    expected = int(sys.argv[1])
    raw = sys.stdin.read()
    sys.stdout.write(raw)
    if raw and not raw.endswith("\n"):
        sys.stdout.write("\n")

    # Join Lean's multi-line wrapping inside `[propext,\n Classical.choice, Quot.sound]`
    normalized = re.sub(r",\n\s+", ", ", raw)
    lines = [line for line in normalized.splitlines() if line.strip()]

    entries = []
    for line in lines:
        m = ENTRY_RE.match(line)
        if not m:
            sys.stderr.write(f"Audit FAILED: unexpected line in Verify.lean output: {line!r}\n")
            return 1
        name, ax_str = m.group(1), m.group(2) or ""
        axs = {a.strip() for a in ax_str.split(",") if a.strip()}
        bad = axs - ALLOWED_AXIOMS
        if bad:
            sys.stderr.write(f"Audit FAILED: disallowed axioms in {name}: {sorted(bad)}\n")
            return 1
        entries.append(name)

    if len(entries) != expected:
        sys.stderr.write(
            f"Audit FAILED: expected {expected} audited declarations, got {len(entries)}\n"
        )
        return 1

    print(
        f"Axiom audit PASSED: {len(entries)}/{expected} declarations use only "
        f"standard axioms {sorted(ALLOWED_AXIOMS)}."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
