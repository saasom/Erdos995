# Third-party notices

## Problem statement adaptation

In `Erdos/Problem995/Defs.lean` and `Challenge.lean`, at upstream revision
`599cfdfc8758de33186b134b3da34563305b7e9c` of `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/995.lean` and
`FormalConjecturesForMathlib/NumberTheory/Lacunary.lean`), `Erdos995.partialSum` has
the same defining expression; we restate `IsLacunary` with explicit coercions and
package the proposition of `Erdos995.erdos_995` as the local definition
`Erdos995Statement`. Those upstream files are copyright 2025–2026 The Formal
Conjectures Authors and licensed under Apache License 2.0.

## Mathematical attribution

Quas–Wierdl's Theorem 2.3 (*Ergodic Theory Dynam. Systems* 30 (2010), 233–262;
`arXiv:math/0409001`), applied to dyadic averages of positive integer dilations with
weights $t^{-1/2}$, gives the universal upper endpoint $o(N\sqrt{\log N})$ by
interpolation; their Theorem B(2), applied to the doubling map at times $2^k$, gives
a lower example along the fixed sequence $2^{2^k}$ for each prescribed positive
normalization $M_N = o(N\sqrt{\log N})$. Boon Suan Ho's Theorem 1.2 at $p = 2$
(`arXiv:2604.18535v3`, 2026) gives one explicit lacunary example beating
$N(\log N)^{1/2-\varepsilon}$ for every positive exponent loss $\varepsilon > 0$.

The Lean 4 formalization here proves the universal upper bound directly by summing
positive excesses (`Upper.lean`) and adapts Ho's repeated-spike construction
(`Lower.lean`) with a stage trial schedule handling any prescribed real gauge
$b_N = o(\sqrt{\log N})$ directly on the circle without ergodic transference.

## Lean and Mathlib

`lean-toolchain` selects the compiler. `lake-manifest.json` records the revisions of
Mathlib and its transitive packages, which retain their upstream licenses.
