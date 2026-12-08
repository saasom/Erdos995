module

public import Erdos.Problem995.Defs
import Mathlib.Dynamics.Ergodic.AddCircle
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Erdős Problem 995 — Universal `o(N √(log N))` Upper Bound
-/

@[expose] public section

open MeasureTheory Filter Asymptotics Set Finset
open scoped Topology ENNReal

namespace Erdos995

local notation "unitVol" => volume.restrict (Icc (0 : ℝ) 1)

/-- Positive integer dilation modulo one preserves Lebesgue measure on the unit interval. -/
theorem measurePreserving_fract_mul (n : ℕ) (hn : 0 < n) :
    MeasurePreserving (fun x : ℝ => Int.fract (x * n)) unitVol unitVol := by
  let q : ℝ → AddCircle (1 : ℝ) := fun x => x
  let r : AddCircle (1 : ℝ) → ℝ := fun y => (AddCircle.equivIco 1 0 y : ℝ)
  have hq : MeasurePreserving q unitVol volume := by
    simpa [q, restrict_Ioc_eq_restrict_Icc] using AddCircle.measurePreserving_mk 1 0
  have hr : Measurable r :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable
  have hrq (x : ℝ) : r (q x) = Int.fract x := by
    simp [r, q, AddCircle.coe_equivIco_mk_apply]
  have hret : r ∘ q =ᵐ[unitVol] id := by
    rw [← restrict_Ico_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ico (0 : ℝ) 1) measurableSet_Ico]
      with x hx using (hrq x).trans (Int.fract_eq_self.mpr hx)
  have hp : MeasurePreserving r volume unitVol := by
    refine ⟨hr, ?_⟩
    rw [← hq.map_eq, Measure.map_map hr hq.measurable, Measure.map_congr hret, Measure.map_id]
  have hm : MeasurePreserving (fun y : AddCircle (1 : ℝ) => n • y) volume volume := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h | h
    · convert MeasurePreserving.id (volume : Measure (AddCircle (1 : ℝ))) using 1
      funext y
      simp [← h]
    · exact (AddCircle.ergodic_nsmul h).1
  have he (x : ℝ) : n • q x = q (x * n) := by
    change n • (x : AddCircle (1 : ℝ)) = ↑(x * ↑n)
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, mul_comm]
  convert hp.comp (hm.comp hq) using 1
  funext x
  exact ((congrArg r (he x)).trans (hrq _)).symm

private noncomputable def excess (η x : ℝ) (t : ℕ) : ℝ :=
  max (|x| / Real.sqrt (t + 1) - η) 0

/-- Truncating before summation gives a quadratic majorant, uniformly in the cutoff. -/
private lemma sum_excess_le {η : ℝ} (hη : 0 < η) (x : ℝ) (m : ℕ) :
    ∑ t ∈ range m, excess η x t ≤ (2 / η) * x ^ 2 := by
  let u (t : ℕ) := min (Real.sqrt t) (|x| / η)
  have step (t : ℕ) : excess η x t ≤ 2 * |x| * (u (t + 1) - u t) := by
    have hs : Real.sqrt (t : ℝ) ≤ Real.sqrt (t + 1) := Real.sqrt_le_sqrt (by linarith)
    have hp : 0 < Real.sqrt (t + 1) := by positivity
    have hs' : u t ≤ u (t + 1) := by simpa [u] using min_le_min_right (|x| / η) hs
    by_cases h : Real.sqrt (t + 1) ≤ |x| / η
    · simp only [u, Nat.cast_add, Nat.cast_one, min_eq_left h, min_eq_left (hs.trans h)]
      apply max_le
      · have hi : 1 ≤ 2 * (Real.sqrt (t + 1) - Real.sqrt (t : ℝ)) * Real.sqrt (t + 1) := by
          nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (t : ℝ) + 1),
            Real.sq_sqrt (Nat.cast_nonneg t : (0 : ℝ) ≤ t),
            sq_nonneg (Real.sqrt (t + 1) - Real.sqrt (t : ℝ))]
        have := mul_le_mul_of_nonneg_left hi (abs_nonneg x)
        have : |x| / Real.sqrt (t + 1) ≤ 2 * |x| * (Real.sqrt (t + 1) - Real.sqrt t) := by
          apply (div_le_iff₀ hp).2
          linarith only [show |x| * 1 ≤ |x| * _ from this]
        linarith
      · exact mul_nonneg (by positivity) (sub_nonneg.mpr hs)
    · have hsmall : |x| / Real.sqrt (t + 1) ≤ η := by
        rw [div_le_iff₀ hp, mul_comm]
        exact ((div_lt_iff₀ hη).mp (lt_of_not_ge h)).le
      simpa [excess, max_eq_right (sub_nonpos.mpr hsmall)] using
        mul_nonneg (by positivity : 0 ≤ 2 * |x|) (sub_nonneg.mpr hs')
  calc
    _ ≤ ∑ t ∈ range m, 2 * |x| * (u (t + 1) - u t) := sum_le_sum fun t _ => step t
    _ = 2 * |x| * (u m - u 0) := by rw [← mul_sum, sum_range_sub]
    _ ≤ 2 * |x| * (|x| / η) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h0 : 0 ≤ u 0 := by dsimp [u]; positivity
      linarith [min_le_right (Real.sqrt m) (|x| / η)]
    _ = _ := by rw [← sq_abs x]; ring

private lemma ae_summable_of_integrals {g : ℕ → ℝ → ℝ}
    (hg : ∀ t, Integrable (g t) unitVol) (hpos : ∀ t x, 0 ≤ g t x)
    (hs : Summable fun t => ∫ x, g t x ∂unitVol) :
    ∀ᵐ x ∂unitVol, Summable fun t => g t x := by
  have hm t := (hg t).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hfin : (∫⁻ x, ∑' t, ENNReal.ofReal (g t x) ∂unitVol) ≠ ⊤ := by
    rw [lintegral_tsum hm]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hg _) (ae_of_all _ (hpos _))]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => integral_nonneg (hpos t)) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hfin] with x hx
  have := ENNReal.tsum_coe_ne_top_iff_summable_coe.mp
    (show (∑' t, ((g t x).toNNReal : ℝ≥0∞)) ≠ ⊤ from hx.ne)
  simpa only [Real.coe_toNNReal _ (hpos _ _)] using this

private lemma dyadic_excess (n : ℕ → ℕ) (hn : ∀ k, 0 < n k) (f : ℝ → ℝ)
    (hf : MemLp f 2 unitVol) {η : ℝ} (hη : 0 < η) :
    ∀ᵐ x ∂unitVol, Tendsto (fun t : ℕ =>
      (∑ k ∈ range (2 ^ (t + 1)), excess η (f (Int.fract (x * n k))) t) / (2 : ℝ) ^ (t + 1))
      atTop (𝓝 0) := by
  let g t x := excess η (f x) t
  let D (k : ℕ) (x : ℝ) := Int.fract (x * n k)
  have hD k : MeasurePreserving (D k) unitVol unitVol := measurePreserving_fract_mul _ (hn k)
  have hg t : Integrable (g t) unitVol :=
    (((hf.integrable (by norm_num)).abs.div_const _).sub (integrable_const η)).pos_part
  have hi t k : Integrable (fun x => g t (D k x)) unitVol :=
    (hD k).integrable_comp_of_integrable (hg t)
  have he t k : (∫ x, g t (D k x) ∂unitVol) = ∫ x, g t x ∂unitVol := by
    have hgm : AEStronglyMeasurable (g t) (Measure.map (D k) unitVol) :=
      (hD k).map_eq.symm ▸ (hg t).1
    simpa only [(hD k).map_eq] using (integral_map (hD k).measurable.aemeasurable hgm).symm
  let A (t : ℕ) (x : ℝ) := (∑ k ∈ range (2 ^ (t + 1)), g t (D k x)) / (2 : ℝ) ^ (t + 1)
  have hA t : Integrable (A t) unitVol :=
    (integrable_finsetSum _ (fun k _ => hi t k)).div_const _
  have hp t x : 0 ≤ A t x := div_nonneg (sum_nonneg (fun _ _ => le_max_right _ _)) (by positivity)
  have heA t : (∫ x, A t x ∂unitVol) = ∫ x, g t x ∂unitVol := by
    simp [A, integral_div, integral_finsetSum _ (fun k _ => hi t k), he]
  have hs : Summable fun t => ∫ x, A t x ∂unitVol := by
    simp_rw [heA]
    apply summable_of_sum_range_le (fun _ => integral_nonneg (fun _ => le_max_right _ _))
      (c := ∫ x, (2 / η) * f x ^ 2 ∂unitVol)
    intro m
    change (∑ i ∈ range m, ∫ x, g i x ∂unitVol) ≤ _
    rw [← integral_finsetSum _ (fun t _ => hg t)]
    exact integral_mono (integrable_finsetSum _ (fun t _ => hg t)) (hf.integrable_sq.const_mul _)
      (fun x => sum_excess_le hη (f x) m)
  exact (ae_summable_of_integrals hA hp hs).mono fun x hx => hx.tendsto_atTop_zero

/-- Interpolate the truncated dyadic averages by monotonicity of the absolute sums. -/
theorem ae_partialSum_log (n : ℕ → ℕ) (hn : ∀ k, 0 < n k) (f : ℝ → ℝ)
    (hf : MemLp f 2 unitVol) : ∀ᵐ α ∂unitVol,
    partialSum n f α =o[atTop] fun N => (N : ℝ) * Real.sqrt (Real.log N) := by
  have h := ae_all_iff.2 (fun j : ℕ => dyadic_excess n hn f hf
    (show (0 : ℝ) < 1 / (j + 1) by positivity))
  filter_upwards [h] with x hx
  rw [isLittleO_iff]
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < ε / 8 by positivity)
  let η : ℝ := 1 / (j + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨m, hm⟩ := eventually_atTop.1 ((hx j).eventually_lt_const hη)
  filter_upwards [eventually_ge_atTop (2 ^ (m + 1))] with N hN
  let t := Nat.log 2 N
  have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hN
  have ht : m + 1 ≤ t := (Nat.le_log_iff_pow_le (by decide) hNpos.ne').2 hN
  have hlow := Nat.pow_log_le_self 2 hNpos.ne'
  have hhi : N ≤ 2 ^ (t + 1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  have h2 : (2 : ℝ) ^ t ≤ N := by exact_mod_cast hlow
  have hlog := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at hlog
  have hlog' : (t : ℝ) + 1 ≤ 4 * Real.log N := by
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
    nlinarith [mul_nonneg (sub_nonneg.mpr (show (1 / 2 : ℝ) ≤ Real.log 2 by
      linarith [Real.log_two_gt_d9])) (Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have hs : Real.sqrt (t + 1) ≤ 2 * Real.sqrt (Real.log N) := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (t : ℝ) + 1),
      Real.sq_sqrt (show 0 ≤ Real.log N by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]),
      Real.sqrt_nonneg ((t : ℝ) + 1), Real.sqrt_nonneg (Real.log N)]
  let a k := f (Int.fract (x * n k))
  have hsum : ∑ k ∈ range (2 ^ (t + 1)), excess η (a k) t ≤ (2 : ℝ) ^ (t + 1) * η := by
    simpa only [mul_comm] using ((div_lt_iff₀ (by positivity)).mp (hm t (by omega))).le
  have hpt k : |a k| ≤ (η + excess η (a k) t) * Real.sqrt (t + 1) := by
    apply (div_le_iff₀ (by positivity)).mp
    unfold excess
    linarith [le_max_left (|a k| / Real.sqrt (t + 1) - η) 0]
  have hh : (2 : ℝ) ^ (t + 1) ≤ 2 * N := by rw [pow_succ]; linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ) * _)]
  calc
    |partialSum n f x N| ≤ ∑ k ∈ range N, |a k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range (2 ^ (t + 1)), |a k| :=
      sum_le_sum_of_subset_of_nonneg (range_mono hhi) (fun _ _ _ => abs_nonneg _)
    _ ≤ ∑ k ∈ range (2 ^ (t + 1)), (η + excess η (a k) t) * Real.sqrt (t + 1) :=
      sum_le_sum fun k _ => hpt k
    _ ≤ ((2 : ℝ) ^ (t + 1) * η + (2 : ℝ) ^ (t + 1) * η) * Real.sqrt (t + 1) := by
      rw [← sum_mul, sum_add_distrib]
      gcongr
      simp
    _ ≤ ((2 * N * η + 2 * N * η) * (2 * Real.sqrt (Real.log N))) := by gcongr
    _ ≤ _ := by
      have hhη : 8 * η ≤ ε := by dsimp [η]; linarith
      calc
        _ = (8 * η) * ((N : ℝ) * Real.sqrt (Real.log N)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hhη (by positivity)

end Erdos995
