# Lean verification of Erdős #995

Import `Erdos.Problem995`. The five Lean files depend only on Mathlib and one another.
All four public results are in the `Erdos995` namespace in [Final.lean](../../Erdos/Problem995/Final.lean).

| Theorem | Result |
| --- | --- |
| `erdos995_disproof` | Negation of DeepMind’s universal little-o statement. |
| `erdos995_sharp_upper` | Almost-everywhere little-o at the single-log square-root scale for every positive integer sequence and every real-valued L² function. |
| `erdos995_general_lower` | For each smaller gauge, a mean-zero lacunary example with almost-everywhere positive infinite limsup, normalized by `N * max 1 (b N)`. |
| `erdos995_erdos_lower_bound` | One sequence and one function work for every positive exponent loss in Erdős’s double-log lower bound. |

Lean accepted the disproof and the historical lower bound directly at the types obtained by copying the upstream declarations and negating the first. The comparison used revision `599cfdfc8758de33186b134b3da34563305b7e9c`. [Problem statement](https://github.com/google-deepmind/formal-conjectures/blob/599cfdfc8758de33186b134b3da34563305b7e9c/FormalConjectures/ErdosProblems/995.lean) · [Lacunarity definition](https://github.com/google-deepmind/formal-conjectures/blob/599cfdfc8758de33186b134b3da34563305b7e9c/FormalConjecturesForMathlib/NumberTheory/Lacunary.lean)

The upper proof sums the positive excess over a truncation threshold at dyadic endpoints. For the lower proof, a zero digit in a power-of-two base represents a zero word in binary. One hit raises every new term of a trial. The square root of the sum of the squared stage spikes dominates each spike, and the summable stage energies give the L² bound before centering.

## Reproduce the checks

With Lean and Mathlib `v4.30.0-rc2`, run from the repository root.

```sh
/opt/homebrew/bin/lake build Erdos.Problem995
grep -rnE '\b(sorry|admit|axiom)\b' Erdos/Problem995 Erdos/Problem995.lean
```

The build passed. The scan returned no matches (exit status 1). The `#print axioms` commands in `Final.lean` reported exactly `[propext, Classical.choice, Quot.sound]` for each public theorem and both private lemmas.
