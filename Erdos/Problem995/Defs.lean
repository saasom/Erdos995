/-
Statement and definitions adapted from google-deepmind/formal-conjectures.
Copyright 2025–2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Erdős Problem 995 — Core Definitions

At upstream revision `599cfdfc8758de33186b134b3da34563305b7e9c` of
`google-deepmind/formal-conjectures`, `partialSum` has the same defining expression.
We restate `IsLacunary` with explicit coercions and package the proposition of
`Erdos995.erdos_995` as the local definition `Erdos995Statement`.
-/

@[expose] public section

open MeasureTheory Filter Asymptotics Set

/-- A sequence `n : ℕ → ℕ` is lacunary (Hadamard lacunary) if there exists `c > 1`
such that `c * n k < n (k + 1)` eventually. Matches `FormalConjectures`'s `IsLacunary`. -/
def IsLacunary (n : ℕ → ℕ) : Prop :=
  ∃ c > (1 : ℝ), ∀ᶠ k in Filter.atTop, c * (n k : ℝ) < (n (k + 1) : ℝ)

namespace Erdos995

/-- The `N`-th partial sum `∑_{k=0}^{N-1} f({α n_k})` of fractional-part dilations. -/
noncomputable def partialSum (n : ℕ → ℕ) (f : ℝ → ℝ) (α : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, f (Int.fract (α * (n k : ℝ)))

/-- Erdős Problem #995 as formalized in `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/995.lean`): does every lacunary integer sequence `n`
and every mean-zero `f ∈ L²([0, 1])` satisfy `∑_{k < N} f({α n_k}) = o(N √(log log N))`
for Lebesgue-a.e. `α ∈ [0, 1]`? -/
def Erdos995Statement : Prop :=
  ∀ (n : ℕ → ℕ), IsLacunary n → ∀ (f : ℝ → ℝ),
    MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) →
    ∫ x in (0 : ℝ)..1, f x = 0 →
    ∀ᵐ α ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)),
      partialSum n f α =o[Filter.atTop] fun N => (N : ℝ) * Real.sqrt (Real.log (Real.log N))

end Erdos995
