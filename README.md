# Erdős Problem #995 — resolved in Lean 4

[![Verify Lean proof](https://github.com/saasom/Erdos995/actions/workflows/verify.yml/badge.svg)](https://github.com/saasom/Erdos995/actions/workflows/verify.yml)

**Human-readable writeup:** [Typeset PDF](paper/erdos995.pdf) ·
[LaTeX source](paper/erdos995.tex) ·
[Research note](notes/995/f1_erdos_995_lacunary.md)

This repository contains a self-contained, Mathlib-only, kernel-checked Lean 4
resolution of [Erdős Problem #995](https://www.erdosproblems.com/995), matching
the exact statement in Google DeepMind's
[`FormalConjectures/ErdosProblems/995.lean`](https://github.com/google-deepmind/formal-conjectures/blob/599cfdfc8758de33186b134b3da34563305b7e9c/FormalConjectures/ErdosProblems/995.lean).

For a lacunary sequence of positive integers $n_1 < n_2 < \cdots$ and
$f \in L^2([0,1])$ with $\int_0^1 f = 0$, Erdős asked whether for almost all
$\alpha \in [0,1]$,

$$S_N(\alpha) = \sum_{k < N} f(\{\alpha n_k\}) = o\!\left(N \sqrt{\log\log N}\right).$$

**The answer is no.** The sharp universal growth threshold is
**$o\!\left(N\sqrt{\log N}\right)$** — an exponential factor larger than
$N\sqrt{\log\log N}$:

1. **Disproof (`Erdos995.erdos995_disproof`):** `¬ Erdos995Statement` — the
   universal $o(N\sqrt{\log\log N})$ conjecture in `FormalConjectures/ErdosProblems/995.lean`
   is false.
2. **Sharp universal upper bound (`Erdos995.erdos995_sharp_upper`):** for *every*
   sequence of positive integers $(n_k)$ and *every* $f \in L^2([0,1])$,
   $S_N(\alpha) = o(N\sqrt{\log N})$ for Lebesgue-almost every $\alpha \in [0,1]$.
3. **Matching sharp counterexample (`Erdos995.erdos995_general_lower`):** for *every*
   prescribed smaller gauge $b_N = o(\sqrt{\log N})$, there exist a lacunary sequence
   $(n_k)$ and a mean-zero $f \in L^2([0,1])$ with
   $\limsup_{N\to\infty} S_N(\alpha)/(N \max(1, b_N)) = +\infty$ for Lebesgue-almost
   every $\alpha \in [0,1]$.
4. **Independent recovery of Erdős's 1949 lower bound (`Erdos995.erdos995_erdos_lower_bound`):**
   recovers the exact statement of Erdős's 1949 lower bound
   (`erdos_995.variants.erdos_lower_bound` in `formal-conjectures`) — a single lacunary
   sequence and mean-zero $f \in L^2([0,1])$ with
   $\limsup_{N\to\infty} S_N(\alpha)/(N(\log\log N)^{1/2-\varepsilon}) = +\infty$ a.e. for
   every $\varepsilon > 0$ — via an independent proof obtained as an immediate corollary of
   the strictly stronger theorem `erdos995_general_lower` (applied to
   $b_N = \sqrt{\log\log N}$), rather than by formalizing Erdős's original 1949 proof.

*(Literature attribution: the sharp $N\sqrt{\log N}$ scale for $n_k = 2^{2^k}$
follows from Theorems B and 2.3 of Quas–Wierdl, *Ergodic Theory Dynam. Systems*
2010 / `arXiv:math/0409001`, and explicit counterexamples beating
$N(\log N)^{1/2-\varepsilon}$ were given by Ho, `arXiv:2604.18535` (2026). This
formalization implements a completely elementary, self-contained dyadic truncation
upper bound and a direct dyadic-spike circle construction beating any prescribed
$b_N = o(\sqrt{\log N})$ without ergodic transference.)*

## Public theorems & DeepMind compatibility

[`Erdos/Problem995/Defs.lean`](Erdos/Problem995/Defs.lean) and
[`Challenge.lean`](Challenge.lean) reproduce the exact
definitions `IsLacunary`, `Erdos995.partialSum`, and `Erdos995.Erdos995Statement`
from `google-deepmind/formal-conjectures` (`599cfdfc`).
[`Erdos/Problem995/Final.lean`](Erdos/Problem995/Final.lean) and
[`Solution.lean`](Solution.lean) prove all four
unconditional theorems using **only Mathlib** (9 Lean module files total including
`Challenge.lean`, `Solution.lean`, and `Audit.lean`, zero `sorry` in the solution
closure, zero custom axioms).

## Reproduce the build and trust audit

The project pins Lean and Mathlib to `v4.35.0` (Mathlib commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`); `lake-manifest.json` records
all resolved package commits, and `comparator.json` / `formalization.yaml`
configure Palomar registry verification. With Git, Elan, and Python 3 installed, run:

```sh
sha256sum --check verification/source-snapshot.sha256
lake exe cache get
lake build
lake env lean Audit.lean | tee axiom-audit.txt
python3 scripts/check_axioms.py axiom-audit.txt
```

On macOS, replace `sha256sum --check` with `shasum -a 256 -c`.
[`Audit.lean`](Audit.lean) prints the axiom dependencies of all four public
theorems. Every report must contain exactly:

```text
[propext, Classical.choice, Quot.sound]
```

See [REQUIREMENTS.md](REQUIREMENTS.md), [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md),
and the [verification record](verification/README.md).
