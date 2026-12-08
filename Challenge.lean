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
The definitions `IsLacunary`, `Erdos995.partialSum`, and `Erdos995.Erdos995Statement` match
`FormalConjectures/ErdosProblems/995.lean` and
`FormalConjecturesForMathlib/NumberTheory/Lacunary.lean` in
`google-deepmind/formal-conjectures` verbatim.

## Mathematical summary

Erdős (1949, 1964) asked whether, for every Hadamard-lacunary sequence of natural numbers
`n : ℕ → ℕ` and every mean-zero `f ∈ L²([0, 1])`, the fractional-part dilation sums
`∑_{k < N} f({α n_k})` satisfy `o(N √(log log N))` for Lebesgue-a.e. `α ∈ [0, 1]`.

The answer is **no**, and the exact threshold is `o(N √(log N))`:

1. `Erdos995.erdos995_disproof`: Negation of `Erdos995Statement`.
2. `Erdos995.erdos995_sharp_upper`: For *every* sequence of positive integers `n : ℕ → ℕ`
   (not necessarily lacunary) and every `f ∈ L²([0, 1])`,
   `∑_{k < N} f({α n_k}) = o(N √(log N))` for Lebesgue-a.e. `α ∈ [0, 1]`.
3. `Erdos995.erdos995_general_lower`: For *every* gauge `b = o(√(log N))`, there exist a
   lacunary sequence `n` and a mean-zero `f ∈ L²([0, 1])` such that
   `limsup_{N → ∞} (∑_{k < N} f({α n_k})) / (N max(1, b(N))) = +∞` a.e.
4. `Erdos995.erdos995_erdos_lower_bound`: Independently recovers the exact statement of
   Erdős's 1949 lower bound (`erdos_995.variants.erdos_lower_bound` in
   `google-deepmind/formal-conjectures`): a single lacunary sequence `n` and mean-zero
   `f ∈ L²([0, 1])` simultaneously satisfy
   `limsup_{N → ∞} (∑_{k < N} f({α n_k})) / (N (log log N)^{1/2 - ε}) = +∞` a.e. for
   every `ε > 0`, proved in `Solution.lean` as an immediate corollary of
   `erdos995_general_lower` rather than by formalizing Erdős's original 1949 construction.

The negative answer to Erdős Problem #995 was previously established by Quas and Wierdl (2010)
and by Boon Suan Ho (arXiv:2604.18535, 2026). This repository provides a self-contained,
Mathlib-only Lean 4 proof of all four results above, verified unconditionally in `Solution.lean`
using only `[propext, Classical.choice, Quot.sound]`.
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

/-- Erdős Problem #995: does every lacunary integer sequence `n` and every mean-zero
`f ∈ L²([0, 1])` satisfy `∑_{k < N} f({α n_k}) = o(N √(log log N))` for Lebesgue-a.e.
`α ∈ [0, 1]`? -/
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

/-- Independent recovery of Erdős's 1949 lower bound (`erdos_995.variants.erdos_lower_bound`
in `google-deepmind/formal-conjectures`): a single lacunary sequence `n` and mean-zero
`f ∈ L²([0, 1])` yield `limsup_{N → ∞} (∑_{k < N} f({α n_k})) / (N (log log N)^{1/2 - ε}) = +∞`
almost everywhere on `[0, 1]` simultaneously for every `ε > 0` (proved in `Solution.lean` as an
immediate corollary of `erdos995_general_lower` rather than from Erdős's 1949 construction). -/
theorem erdos995_erdos_lower_bound :
    ∃ (n : ℕ → ℕ), IsLacunary n ∧ ∃ (f : ℝ → ℝ),
      MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)) ∧ (∫ x in (0 : ℝ)..1, f x) = 0 ∧
      ∀ ε > (0 : ℝ), ∀ᵐ α ∂(volume.restrict (Icc (0 : ℝ) 1)),
        atTop.limsup (fun N => (((partialSum n f α N) /
          ((N : ℝ) * (Real.log (Real.log N)) ^ ((1 : ℝ) / 2 - ε)) : ℝ) : EReal)) = ⊤ := by sorry

end Erdos995
