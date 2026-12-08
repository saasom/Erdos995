# Third-party notices

## Problem statement adaptation

The problem definitions in `Erdos/Problem995/Defs.lean` (`IsLacunary`,
`Erdos995.partialSum`, and `Erdos995.Erdos995Statement`) are adapted verbatim
from `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/995.lean`
and `FormalConjecturesForMathlib/NumberTheory/Lacunary.lean`, revision
`599cfdfc8758de33186b134b3da34563305b7e9c`), copyright 2025–2026 The Formal
Conjectures Authors, licensed under Apache License 2.0.

## Mathematical attribution

The sharp $N\sqrt{\log N}$ universal threshold for $L^2$ averages along lacunary
or sparse subsequences follows from Theorems B and 2.3 of Quas–Wierdl
(*Ergodic Theory Dynam. Systems*, 2010; `arXiv:math/0409001`), and explicit
lacunary counterexamples beating $(\log N)^{1/2-\varepsilon}$ were also given
by Ho (`arXiv:2604.18535`, 2026). The Lean 4 formalization here implements a
completely self-contained direct dyadic-spike construction (closing the
$\varepsilon$-loss for any prescribed $b_N = o(\sqrt{\log N})$) and a direct
dyadic truncation proof of the matching $o(N\sqrt{\log N})$ upper bound.

## Lean and Mathlib

Lean, Mathlib, and their transitive package dependencies are fetched at the
revisions recorded in `lake-manifest.json` and retain their upstream licenses.
