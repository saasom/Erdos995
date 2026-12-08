/-
Statement and definitions adapted from google-deepmind/formal-conjectures.
Copyright 2025–2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Data.EReal.Basic

/-!
# Erdős Problem 995 — Palomar Challenge Surface

This Challenge module states the four main theorems of the Lean 4 formalization of
Erdős Problem #995 (`erdosproblems.com/995`), using only Lean core and canonical Mathlib.
At upstream revision `599cfdfc8758de33186b134b3da34563305b7e9c` of
`google-deepmind/formal-conjectures`, `Erdos995.partialSum` has the same defining expression;
we restate `IsLacunary` with explicit coercions and package the proposition of
`Erdos995.erdos_995` as the local definition `Erdos995.Erdos995Statement`.

## Mathematical summary

In the formal statement `n : ℕ → ℕ`, and the sum is over `0 ≤ k < N`. Lacunarity means that
some `c > 1` satisfies `c * (n k : ℝ) < (n (k + 1) : ℝ)` for all sufficiently large `k`.
The modern formulation of Erdős Problem #995 asks whether, for every lacunary sequence
`n : ℕ → ℕ` and every mean-zero real `f ∈ L²([0, 1])`, the fractional-part dilation sums
`∑_{k < N} f({α n_k})` satisfy `o(N √(log log N))` for Lebesgue-a.e. `α ∈ [0, 1]`.

The answer is **no**, and the sharp universal estimate is `o(N √(log N))`:

1. `Erdos995.erdos995_disproof`: Negation of `Erdos995Statement`.
2. `Erdos995.erdos995_sharp_upper`: For *every* sequence `n : ℕ → ℕ` with `n k > 0` for
   every `k` (no lacunarity or zero-mean hypothesis) and every real `f ∈ L²([0, 1])`,
   `∑_{k < N} f({α n_k}) = o(N √(log N))` for Lebesgue-a.e. `α ∈ [0, 1]`.
3. `Erdos995.erdos995_general_lower`: For *every* prescribed real gauge `b = o(√(log N))`,
   there exist a lacunary sequence `n` and a mean-zero real `f ∈ L²([0, 1])` such that
   `limsup_{N → ∞} (∑_{k < N} f({α n_k})) / (N max(1, b(N))) = +∞` a.e.
4. `Erdos995.erdos995_erdos_lower_bound`: There is one pair `(n, f)` (lacunary `n`,
   mean-zero real `f ∈ L²([0, 1])`) such that, for every `ε > 0`,
   `limsup_{N → ∞} (∑_{k < N} f({α n_k})) / (N (log log N)^{1/2 - ε}) = +∞` for almost
   every `α`. Erdős proved `limsup S_N / N = +∞` a.e. in Theorem 1, eq. (3), of his 1949
   paper, announced the double-log strengthening on p. 52 in eq. (6) as a modification (with
   upper estimate (7)), and in 1964 (p. 58, eq. (15)) explicitly stated that one example works
   for every `ε > 0`. Proved in `Erdos/Problem995/Final.lean` from the witness lemma
   underlying `erdos995_general_lower` and re-exported by `Solution.lean`.

Quas–Wierdl (2010, Theorems 2.3 and B(2)) establish the sharp universal upper endpoint and
lower examples along `2^{2^k}`; the lower proof here adapts Boon Suan Ho's repeated-spike
construction (`arXiv:2604.18535v3`, Theorem 1.2 at `p = 2` and §6) with a stage trial
schedule tailored to an arbitrary prescribed gauge `b_N = o(√(log N))`, working directly on
the circle without ergodic transference. All four theorems are proved in
`Erdos/Problem995/Final.lean` and re-exported in `Solution.lean` using only
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

open MeasureTheory Filter Asymptotics Set

/-- A sequence `n : ℕ → ℕ` is lacunary (Hadamard lacunary) if there exists `c > 1`
such that `c * n k < n (k + 1)` eventually. -/
def IsLacunary (n : ℕ → ℕ) : Prop :=
  ∃ c > (1 : ℝ), ∀ᶠ k in Filter.atTop, c * (n k : ℝ) < (n (k + 1) : ℝ)

namespace Erdos995

/-- The `N`-th partial sum `∑_{k=0}^{N-1} f({α n_k})` of fractional-part dilations. -/
noncomputable def partialSum (n : ℕ → ℕ) (f : ℝ → ℝ) (α : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, f (Int.fract (α * (n k : ℝ)))

/-- The modern formulation of Erdős Problem #995: does every lacunary sequence `n : ℕ → ℕ`
and every mean-zero real `f ∈ L²([0, 1])` satisfy
`∑_{k < N} f({α n_k}) = o(N √(log log N))` for Lebesgue-a.e. `α ∈ [0, 1]`? -/
def Erdos995Statement : Prop :=
  ∀ (n : ℕ → ℕ), IsLacunary n → ∀ (f : ℝ → ℝ),
    MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) →
    ∫ x in (0 : ℝ)..1, f x = 0 →
    ∀ᵐ α ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)),
      partialSum n f α =o[Filter.atTop] fun N => (N : ℝ) * Real.sqrt (Real.log (Real.log N))

/-- Disproof of Erdős Problem #995 (`¬ Erdos995Statement`). -/
theorem erdos995_disproof : ¬ Erdos995Statement := by sorry

/-- Sharp universal upper bound: for every sequence of positive integers `n` and every
`f ∈ L²([0, 1])`, `∑_{k < N} f({α n_k}) = o(N √(log N))` for Lebesgue-a.e. `α ∈ [0, 1]`. -/
theorem erdos995_sharp_upper (n : ℕ → ℕ) (hn : ∀ k, 0 < n k) (f : ℝ → ℝ)
    (hf : MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    ∀ᵐ α ∂(volume.restrict (Icc (0 : ℝ) 1)),
      partialSum n f α =o[atTop] fun N => (N : ℝ) * Real.sqrt (Real.log N) := by sorry

/-- Sharp matching lower bound: for every gauge `b = o(√(log N))`, there exist a lacunary
sequence `n` and a mean-zero `f ∈ L²([0, 1])` such that the normalized partial sums have
`limsup = +∞` almost everywhere on `[0, 1]`. -/
theorem erdos995_general_lower (b : ℕ → ℝ)
    (hb : b =o[atTop] fun N => Real.sqrt (Real.log N)) :
    ∃ (n : ℕ → ℕ), IsLacunary n ∧ ∃ (f : ℝ → ℝ),
      MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)) ∧ (∫ x in (0 : ℝ)..1, f x) = 0 ∧
      ∀ᵐ α ∂(volume.restrict (Icc (0 : ℝ) 1)), atTop.limsup (fun N => (((partialSum n f α N) /
        ((N : ℝ) * max 1 (b N)) : ℝ) : EReal)) = ⊤ := by sorry

/-- Quantitative double-log lower bound matching `erdos_995.variants.erdos_lower_bound`
in `google-deepmind/formal-conjectures`: there is one pair `(n, f)` (lacunary `n`, mean-zero
real `f ∈ L²([0, 1])`) such that, for every `ε > 0`,
`limsup_{N → ∞} (∑_{k < N} f({α n_k})) / (N (log log N)^{1/2 - ε}) = +∞` for almost every
`α ∈ [0, 1]`. Proved in `Final.lean` from the witness lemma underlying `erdos995_general_lower`
and re-exported by `Solution.lean`. -/
theorem erdos995_erdos_lower_bound :
    ∃ (n : ℕ → ℕ), IsLacunary n ∧ ∃ (f : ℝ → ℝ),
      MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)) ∧ (∫ x in (0 : ℝ)..1, f x) = 0 ∧
      ∀ ε > (0 : ℝ), ∀ᵐ α ∂(volume.restrict (Icc (0 : ℝ) 1)),
        atTop.limsup (fun N => (((partialSum n f α N) /
          ((N : ℝ) * (Real.log (Real.log N)) ^ ((1 : ℝ) / 2 - ε)) : ℝ) : EReal)) = ⊤ := by sorry

end Erdos995
