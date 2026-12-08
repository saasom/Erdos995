# Verification record

The standalone release package was built and audited on 8 December 2026
(completed at 10:33:14 UTC).

## Standalone build

`lake build` completed successfully: **3,332 jobs** (wall time ~20s). This build
started with no `.lake/build` directory and compiled all packaged Lean sources
from scratch against pinned Mathlib.

- Lean: `leanprover/lean4:v4.30.0-rc2`.
- Mathlib commit: `5450b53e5ddc75d46418fabb605edbf36bd0beb6`.
- Local source package: **7 Lean files, 760 lines** (`Audit.lean`, `Erdos.lean`,
  `Erdos/Problem995.lean`, and `Erdos/Problem995/{Defs,Upper,Lower,Final}.lean`),
  importing only Mathlib.
- All 7 entries in [source-snapshot.sha256](source-snapshot.sha256) passed
  SHA-256 verification.

## Actual endpoint audit

[axiom-audit.txt](axiom-audit.txt) is the unedited output of
`lake env lean Audit.lean`. Lean exited successfully, and
`scripts/check_axioms.py` confirmed that all four public endpoints
(`erdos995_disproof`, `erdos995_sharp_upper`, `erdos995_general_lower`, and
`erdos995_erdos_lower_bound`) depend on exactly:

```text
[propext, Classical.choice, Quot.sound]
```

## Reproduce

```sh
sha256sum --check verification/source-snapshot.sha256
lake exe cache get
lake build
lake env lean Audit.lean | tee axiom-audit.txt
python3 scripts/check_axioms.py axiom-audit.txt
```

On macOS, use `shasum -a 256 -c verification/source-snapshot.sha256`.

Final theorem source (`Erdos/Problem995/Final.lean`) SHA-256:
`561c43fcc66156bf2d65d503936a4490dc18b1f1d0ba81125e793754588d5e42`.
