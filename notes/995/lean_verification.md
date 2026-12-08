# Lean verification of Erdős #995

The `Erdos.Problem995` import closure contains five project files (`Erdos/Problem995.lean` and `Erdos/Problem995/{Defs,Upper,Lower,Final}.lean`); the standalone package contains nine Lean files (adding `Erdos.lean`, `Challenge.lean`, `Solution.lean`, and `Audit.lean`). All files depend only on Mathlib and one another. All four public results are in the `Erdos995` namespace in [Final.lean](../../Erdos/Problem995/Final.lean) and re-exported by [Solution.lean](../../Solution.lean).

| Theorem | Result |
| --- | --- |
| `erdos995_disproof` | Negation of `Erdos995Statement` (packaging `Erdos995.erdos_995`). |
| `erdos995_sharp_upper` | Almost-everywhere little-o at the single-log square-root scale for every positive integer sequence and every real-valued $L^2$ function. |
| `erdos995_general_lower` | For each prescribed real gauge $b_N = o(\sqrt{\log N})$, a mean-zero lacunary example with almost-everywhere positive infinite limsup, normalized by `N * max 1 (b N)`. |
| `erdos995_erdos_lower_bound` | One pair `(n, f)` such that, for every $\varepsilon > 0$, the double-log normalized limsup is $+\infty$ almost everywhere. |

At upstream revision `599cfdfc8758de33186b134b3da34563305b7e9c` of `google-deepmind/formal-conjectures`, `partialSum` has the same defining expression; we restate `IsLacunary` with explicit coercions and package the proposition of `Erdos995.erdos_995` as `Erdos995Statement`. [Problem statement](https://github.com/google-deepmind/formal-conjectures/blob/599cfdfc8758de33186b134b3da34563305b7e9c/FormalConjectures/ErdosProblems/995.lean) · [Lacunarity definition](https://github.com/google-deepmind/formal-conjectures/blob/599cfdfc8758de33186b134b3da34563305b7e9c/FormalConjecturesForMathlib/NumberTheory/Lacunary.lean)

The upper proof (`Upper.lean`) sums the positive excess $(|y|/\sqrt{t+1} - \eta)_+$ over a truncation threshold at dyadic endpoints. For the lower proof (`Lower.lean`), a zero digit in base $d = W r^2$ raises every new term of a trial. The square root of the sum of the squared stage spikes dominates each spike, and the summable stage energies give the $L^2$ bound before centering.

## Reproduce the checks

Use the toolchain in `lean-toolchain` and the Mathlib revision in `lake-manifest.json`. Run from the repository root:

```sh
lake build
lake env lean Audit.lean | tee axiom-audit.txt
python3 scripts/check_axioms.py axiom-audit.txt
```

`Audit.lean` prints the axiom dependencies of the four public endpoints (`[propext, Classical.choice, Quot.sound]`).
