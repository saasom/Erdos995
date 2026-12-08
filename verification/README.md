# Verification record

The standalone release package was updated for Lean 4.35.0 module mode and
Palomar Comparator verification on 8 December 2026.

## Standalone build

`lake build` completed successfully: **3,622 jobs**. All proof modules compile
with zero warnings and zero `sorry` (`Challenge.lean` carries deliberate
`by sorry` placeholders for Comparator, matched by unconditional proofs in
`Solution.lean`).

- Lean: `leanprover/lean4:v4.35.0`.
- Mathlib commit: `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- Local source package: **9 Lean module files** (`Audit.lean`, `Challenge.lean`,
  `Solution.lean`, `Erdos.lean`, `Erdos/Problem995.lean`, and
  `Erdos/Problem995/{Defs,Upper,Lower,Final}.lean`), importing only Mathlib.
- All 9 entries in [source-snapshot.sha256](source-snapshot.sha256) passed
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
`bf20c76918432ceb7809cd5021e8456368e4d399e520eb851fe04ed4819d1a35`.
