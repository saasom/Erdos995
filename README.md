# Erdős Problem #995 — resolved in Lean 4

[![Verify Lean proof](https://github.com/saasom/Erdos995/actions/workflows/verify.yml/badge.svg)](https://github.com/saasom/Erdos995/actions/workflows/verify.yml)

**Human-readable writeup:** [Typeset PDF](paper/erdos995.pdf) ·
[LaTeX source](paper/erdos995.tex) ·
[Research note](notes/995/f1_erdos_995_lacunary.md)

This repository contains a self-contained, Mathlib-only, kernel-checked Lean 4
resolution of the modern formulation of [Erdős Problem #995](https://www.erdosproblems.com/995),
aligned with Google DeepMind's
[`FormalConjectures/ErdosProblems/995.lean`](https://github.com/google-deepmind/formal-conjectures/blob/599cfdfc8758de33186b134b3da34563305b7e9c/FormalConjectures/ErdosProblems/995.lean).

In the formal statement $n : \mathbb{N} \to \mathbb{N}$, and the sum is over $0 \le k < N$.
Lacunarity means that some $c > 1$ satisfies $c\, n_k < n_{k+1}$ for all sufficiently large $k$.
For a lacunary sequence $n : \mathbb{N} \to \mathbb{N}$ and real $f \in L^2([0,1])$ with
$\int_0^1 f = 0$, the modern formulation asks whether for almost all $\alpha \in [0,1]$,

$$S_N(\alpha) = \sum_{k < N} f(\{\alpha n_k\}) = o\!\left(N \sqrt{\log\log N}\right).$$

**The answer is no.** The sharp universal estimate is $S_N = o(N\sqrt{\log N})$ almost
everywhere. For large $N$, its normalization exceeds $N\sqrt{\log\log N}$ by the
polylogarithmic factor $\sqrt{\log N / \log\log N}$:

1. **Disproof (`Erdos995.erdos995_disproof`):** `¬ Erdos995Statement` — the
   universal $o(N\sqrt{\log\log N})$ proposition of `Erdos995.erdos_995` in
   `FormalConjectures/ErdosProblems/995.lean` is false.
2. **Sharp universal upper bound (`Erdos995.erdos995_sharp_upper`):** for *every*
   sequence $n : \mathbb{N} \to \mathbb{N}$ satisfying $n_k > 0$ for every $k$ (with no
   lacunarity or zero-mean assumption) and *every* real $f \in L^2([0,1])$,
   $S_N(\alpha) = o(N\sqrt{\log N})$ for Lebesgue-almost every $\alpha \in [0,1]$.
3. **Matching sharp counterexample (`Erdos995.erdos995_general_lower`):** for *every*
   prescribed real gauge $b_N = o(\sqrt{\log N})$, there exist a lacunary sequence
   $(n_k)$ and a mean-zero real $f \in L^2([0,1])$ with
   $\limsup_{N\to\infty} S_N(\alpha)/(N \max(1, b_N)) = +\infty$ for Lebesgue-almost
   every $\alpha \in [0,1]$.
4. **Recovery of Erdős's quantitative lower bound (`Erdos995.erdos995_erdos_lower_bound`):**
   there is one pair $(n, f)$ (lacunary $n$, mean-zero real $f \in L^2([0,1])$) such that,
   for every $\varepsilon > 0$,
   $\limsup_{N\to\infty} S_N(\alpha)/(N(\log\log N)^{1/2-\varepsilon}) = +\infty$ for
   almost every $\alpha$. Erdős proved $\limsup S_N / N = +\infty$ almost everywhere in
   Theorem 1, equation (3), of his 1949 paper, announced the quantitative double-log
   strengthening on p. 52 in equation (6) as a modification of that construction (with the
   upper estimate in equation (7)), and in 1964 (p. 58, equation (15)) explicitly stated that
   one example works for every $\varepsilon > 0$ (with the upper estimate in equation (16)).
   This declaration matches `erdos_995.variants.erdos_lower_bound` in `formal-conjectures`
   and is proved in `Final.lean` from the witness lemma underlying `erdos995_general_lower`
   (re-exported by `Solution.lean`).

### Literature attribution & proof method

- **Quas–Wierdl (2010, *Ergodic Theory Dynam. Systems* 30, 233–262; `arXiv:math/0409001`):**
  Theorem 2.3, applied to dyadic averages of positive integer dilations with weights
  $t^{-1/2}$, gives the universal upper endpoint by interpolation. Theorem B(2), applied to
  the doubling map at times $2^k$, gives a lower example along the fixed sequence $2^{2^k}$
  for each prescribed positive normalization $M_N = o(N\sqrt{\log N})$.
- **Boon Suan Ho (`arXiv:2604.18535v3`, 2026):** Theorem 1.2 at $p = 2$ gives one explicit
  lacunary example beating $N(\log N)^{1/2-\varepsilon}$ for every positive exponent loss
  $\varepsilon > 0$.
- **This formalization:** The upper proof (`Upper.lean`) sums positive excesses
  $(|f(\{\alpha n_k\})|/\sqrt{t+1} - \eta)_+$ directly via Tonelli's theorem. The lower
  proof (`Lower.lean`) adapts Ho's repeated-spike construction: one zero word raises every
  new term of a dyadic trial. For a prescribed real gauge $b_N = o(\sqrt{\log N})$, stage
  $s$ chooses a scale $r$ and runs $(s + 1) r^2$ trials so that its height $r / 2^s$ is at
  least $4(s + 1)\max(1, b_N)$ at every trial endpoint. The proof works directly on the
  circle without ergodic transference.

## Public theorems & DeepMind compatibility

At upstream revision `599cfdfc8758de33186b134b3da34563305b7e9c` of
`google-deepmind/formal-conjectures`, `Erdos995.partialSum` has the same defining
expression; [`Erdos/Problem995/Defs.lean`](Erdos/Problem995/Defs.lean) and
[`Challenge.lean`](Challenge.lean) restate `IsLacunary` with explicit coercions and package
the proposition of `Erdos995.erdos_995` as the local definition `Erdos995.Erdos995Statement`.
[`Erdos/Problem995/Final.lean`](Erdos/Problem995/Final.lean) proves all four theorems under
their displayed hypotheses and [`Solution.lean`](Solution.lean) re-exports them, using
**only Mathlib** (9 Lean module files total including `Challenge.lean`, `Solution.lean`,
and `Audit.lean`, zero `sorry` in the solution closure, zero custom axioms).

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
