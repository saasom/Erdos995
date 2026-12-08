#!/usr/bin/env python3
"""Check the actual Lean axiom reports for all public release endpoints."""

from pathlib import Path
import re
import sys

EXPECTED = {
    "Erdos995.erdos995_disproof",
    "Erdos995.erdos995_sharp_upper",
    "Erdos995.erdos995_general_lower",
    "Erdos995.erdos995_erdos_lower_bound",
}
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def check(text: str) -> None:
    if re.search(r"\berror:|\bsorryAx\b", text):
        raise ValueError("Lean reported an error or an unfinished proof")
    reports = re.findall(
        r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text, re.S
    )
    if len(reports) != len(EXPECTED) or {name for name, _ in reports} != EXPECTED:
        raise ValueError(
            "Missing, duplicate, or unexpected endpoint axiom report: "
            f"got {[name for name, _ in reports]}"
        )
    for name, axes in reports:
        actual = {item.strip() for item in axes.split(",") if item.strip()}
        if actual != STANDARD:
            raise ValueError(f"Unexpected axioms for {name}: {sorted(actual)}")


if __name__ == "__main__":
    check(Path(sys.argv[1]).read_text())
    print(f"All {len(EXPECTED)} public endpoints use exactly Lean's three standard axioms.")
