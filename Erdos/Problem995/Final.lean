module

public import Erdos.Problem995.Lower
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Data.EReal.Basic

/-!
# Erdős Problem 995 — Main Public Theorems
-/

@[expose] public section

open MeasureTheory Filter Asymptotics Set
open scoped Topology

namespace Erdos995

local notation "μ₁" => volume.restrict (Icc (0 : ℝ) 1)
local notation "g₀" => (fun N : ℕ => Real.sqrt (Real.log (Real.log N)))

private lemma gauge_small : g₀ =o[atTop] fun N : ℕ => Real.sqrt (Real.log N) := by
  simpa only [Function.comp_def, Real.sqrt_eq_rpow] using
    (isLittleO_log_rpow_rpow_atTop (1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)).comp_tendsto
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma limsup_of_bounds {S b d : ℕ → ℝ}
    (h : ∀ m K : ℕ, ∃ N ≥ K, 0 < N ∧ (m : ℝ) * ((N : ℝ) * max 1 (b N)) ≤ S N)
    (hd : ∀ᶠ N in atTop, 0 < d N ∧ d N ≤ max 1 (b N)) :
    atTop.limsup (fun N => ((S N / ((N : ℝ) * d N) : ℝ) : EReal)) = ⊤ := by
  apply top_unique
  rw [le_limsup_iff]
  intro y hy
  obtain ⟨z, hyz, -⟩ := EReal.exists_between_coe_real hy
  obtain ⟨m, hm⟩ := exists_nat_gt z
  obtain ⟨K, hK⟩ := eventually_atTop.1 hd
  apply frequently_atTop.2
  intro A
  obtain ⟨N, hN, hpos, hlarge⟩ := h m (max K A)
  obtain ⟨hdpos, hdb⟩ := hK N (le_trans (le_max_left ..) hN)
  refine ⟨N, (le_max_right ..).trans hN, hyz.trans_le (EReal.coe_le_coe_iff.2 (hm.le.trans ?_))⟩
  apply (le_div_iff₀ (by positivity)).2
  exact le_trans (by gcongr) hlarge

/-- Universal endpoint for arbitrary sequences of positive integral dilations. -/
theorem erdos995_sharp_upper (n : ℕ → ℕ) (hn : ∀ k, 0 < n k) (f : ℝ → ℝ)
    (hf : MemLp f 2 μ₁) :
    ∀ᵐ α ∂μ₁, partialSum n f α =o[atTop] fun N => (N : ℝ) * Real.sqrt (Real.log N) :=
  ae_partialSum_log n hn f hf

/-- Every prescribed smaller gauge admits a lacunary counterexample. -/
theorem erdos995_general_lower (b : ℕ → ℝ)
    (hb : b =o[atTop] fun N => Real.sqrt (Real.log N)) :
    ∃ (n : ℕ → ℕ), IsLacunary n ∧ ∃ (f : ℝ → ℝ),
      MemLp f 2 μ₁ ∧ (∫ x in (0 : ℝ)..1, f x) = 0 ∧
      ∀ᵐ α ∂μ₁, atTop.limsup (fun N => (((partialSum n f α N) /
        ((N : ℝ) * max 1 (b N)) : ℝ) : EReal)) = ⊤ := by
  obtain ⟨n, hn, f, hf, hmean, h⟩ := exists_large_partialSums b hb
  refine ⟨n, hn, f, hf, hmean, h.mono fun α hα => limsup_of_bounds hα ?_⟩
  exact .of_forall fun N => ⟨lt_of_lt_of_le zero_lt_one (le_max_left ..), le_rfl⟩

theorem erdos995_disproof : ¬ Erdos995Statement := by
  intro H
  obtain ⟨n, hn, f, hf, hmean, h⟩ := exists_large_partialSums g₀ gauge_small
  have : NeZero (volume (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  obtain ⟨α, hα, hu⟩ := (h.and (H n hn f hf hmean)).exists
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hu.def zero_lt_one)
  obtain ⟨N, hN, hpos, hlarge⟩ := hα 2 K
  have hub := hK N hN
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ) * g₀ N),
    one_mul] at hub
  have hscale : (N : ℝ) * g₀ N ≤ N * max 1 (g₀ N) := by gcongr; exact le_max_right ..
  have hgt : 0 < (N : ℝ) * max 1 (g₀ N) := mul_pos (by exact_mod_cast hpos)
    (lt_of_lt_of_le zero_lt_one (le_max_left ..))
  norm_num only [Nat.cast_ofNat] at hlarge
  linarith [le_abs_self (partialSum n f α N)]

/-- The same witnesses work for every positive exponent loss. -/
theorem erdos995_erdos_lower_bound :
    ∃ (n : ℕ → ℕ), IsLacunary n ∧ ∃ (f : ℝ → ℝ),
      MemLp f 2 μ₁ ∧ (∫ x in (0 : ℝ)..1, f x) = 0 ∧
      ∀ ε > (0 : ℝ), ∀ᵐ α ∂μ₁,
        atTop.limsup (fun N => (((partialSum n f α N) /
          ((N : ℝ) * (Real.log (Real.log N)) ^ ((1 : ℝ) / 2 - ε)) : ℝ) : EReal)) = ⊤ := by
  obtain ⟨n, hn, f, hf, hmean, h⟩ := exists_large_partialSums g₀ gauge_small
  refine ⟨n, hn, f, hf, hmean, fun ε hε => h.mono fun α hα => limsup_of_bounds hα ?_⟩
  have hlog := (Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop 1
  filter_upwards [hlog] with N hN
  refine ⟨Real.rpow_pos_of_pos (zero_lt_one.trans_le hN) _, le_trans ?_ (le_max_right ..)⟩
  exact (Real.sqrt_eq_rpow _).symm ▸ Real.rpow_le_rpow_of_exponent_le hN (sub_le_self _ hε.le)

end Erdos995
