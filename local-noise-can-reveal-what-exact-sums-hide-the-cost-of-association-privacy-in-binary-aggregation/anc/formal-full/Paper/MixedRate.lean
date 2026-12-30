import Paper.MixedGrowthNumeric
import Paper.SwapApplied
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false
set_option maxRecDepth 1024

namespace Paper

open scoped BigOperators Topology Asymptotics
open Filter

variable {T : ℕ}

noncomputable def mixedOrderConstant (ε : ℝ) : ℝ :=
  mixedGrowthFactor (Real.exp ε) * swapGrowingConstant (Real.exp ε) (swapSampleInterval ε) 12

theorem mixedOrderConstant_pos (ε : ℝ) : 0 < mixedOrderConstant ε := by
  have hS := swapSampleInterval_pos ε
  have hK : 0 < swapInterpolationConstant (swapSampleInterval ε) := by
    unfold swapInterpolationConstant
    positivity
  have hM : 0 < max 1 (swapTaylorConstant (Real.exp ε)*swapSampleInterval ε) :=
    zero_lt_one.trans_le (le_max_left _ _)
  have hW : 0 < max (2*(12 : ℝ)) 4 := (by norm_num : (0 : ℝ) < 4).trans_le (le_max_right _ _)
  unfold mixedOrderConstant mixedGrowthFactor swapGrowingConstant
  positivity

/-- The quantitative distinct-coordinate estimate in Appendix B.2, with
exponent 5h before the additional raw-moment grouping. -/
theorem scaledMixedMomentGap_growing (Q : Channel T) {μ : Fin T → ℝ}
    (hcal : Calibrated Q μ) {ε : ℝ} (hQ : PureLDP Q ε) (hT : 0 < T)
    {n h j : ℕ} (hn : 2 ≤ n) (hh : 2 ≤ h) (hj : 0 < j) (hjh : j ≤ h) (hD : D Q n ≤ 1/8) :
    |scaledMixedMomentGap Q μ j| ≤
      mixedOrderConstant ε^h * (h : ℝ)^(5*h) *
        ((n : ℝ)^((h : ℝ)/2-1) * D Q n + (n : ℝ)^(-(31 : ℝ)*(h : ℝ))) := by
  let R := Real.exp ε
  let C := swapGrowingConstant R (swapSampleInterval ε) 12
  let A := (n : ℝ)^((h : ℝ)/2-1) * D Q n + (n : ℝ)^(-(31 : ℝ)*(h : ℝ))
  let e := C^h * (h : ℝ)^h * A
  have hC : 0 < C := by
    have hS := swapSampleInterval_pos ε
    have hK : 0 < swapInterpolationConstant (swapSampleInterval ε) := by
      unfold swapInterpolationConstant
      positivity
    have hM : 0 < max 1 (swapTaylorConstant R*swapSampleInterval ε) :=
      zero_lt_one.trans_le (le_max_left _ _)
    have hW : 0 < max (2*(12 : ℝ)) 4 := (by norm_num : (0 : ℝ) < 4).trans_le (le_max_right _ _)
    unfold C swapGrowingConstant
    positivity
  have hA : 0 ≤ A := add_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (D_mem_unitInterval Q n).1) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have he : 0 ≤ e := by unfold e; positivity
  have hg := scaledMixedMomentGap_le_from_swaps Q hcal hQ hT hj
    (show j ≤ 64*h+1 by omega) he
  have hSwap (c : Fin T → Fin j) (r : Row T) (_ : 0 < projectionScale Q (fairDirection r) (64*h+1))
      (ℓ : ℕ) (_ : 0 < ℓ) (hℓ : ℓ ≤ j) (d : Fin j) (b b' : Row j) :
      |swapDifference (fun b => projectionCumulant (Q.weight (coloredRow c r b))
        (rowProjection (normalizedDirection Q (fairDirection r) (64*h+1))) ℓ) d b b'| ≤ e := by
    have hb := normalized_rowCumulant_swap_growing Q (fairDirection r) hQ (colorClass c d)
      (coloredRow c r b) (coloredRow c r b') hn (show 1 ≤ h by omega) (hℓ.trans hjh) hD
    change _ ≤ e at hb
    simpa [swapDifference, twoPairRealGap, fourSwappedMass, fourSwappedRows,
      coloredRow_replaceBit, sub_sub] using hb
  refine (hg hSwap).trans ((mixedGrowth_numeric hh hj hjh (Real.exp_nonneg ε) he).trans_eq ?_)
  unfold e C mixedOrderConstant R
  rw [mul_pow, show 5*h = 4*h+h by omega, pow_add]
  ring

/-- Lemma 5 with an independent divergent sample-count sequence. -/
theorem scaledMixedMomentGap_tendsto_zero_along {ε : ℝ} {k j : ℕ}
    (hk : 2 ≤ k) (hj : 2 ≤ j) (hjk : j ≤ k)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (T : ℕ → ℕ) (hT : ∀ n, 0 < T n)
    (Q : ∀ n, Channel (T n)) (μ : ∀ n, Fin (T n) → ℝ)
    (hQ : ∀ n, PureLDP (Q n) ε) (hcal : ∀ n, Calibrated (Q n) (μ n))
    (hsmall : Tendsto (fun n : ℕ => (N n : ℝ)^((k : ℝ)/2-1)*D (Q n) (N n)) atTop (𝓝 0)) :
    Tendsto (fun n => scaledMixedMomentGap (Q n) (μ n) j) atTop (𝓝 0) := by
  have hTail : Tendsto (fun n : ℕ => (N n : ℝ)^(-(31 : ℝ)*(k : ℝ))) atTop (𝓝 0) := by
    have hk₀ : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hpow : Tendsto (fun x : ℝ => x^(-(31*(k : ℝ)))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (mul_pos (by norm_num) hk₀)
    have hcast : Tendsto (fun n : ℕ => (N n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
    have ht := hpow.comp hcast
    change Tendsto (fun n : ℕ => (N n : ℝ)^(-(31*(k : ℝ)))) atTop (𝓝 0) at ht
    rw [neg_mul]
    exact ht
  have hsum : Tendsto (fun n : ℕ => (N n : ℝ)^((k : ℝ)/2-1)*D (Q n) (N n) +
      (N n : ℝ)^(-(31 : ℝ)*(k : ℝ))) atTop (𝓝 0) := by
    simpa only [add_zero] using hsmall.add hTail
  have hscaled : Tendsto (fun n : ℕ => mixedOrderConstant ε^k*(k : ℝ)^(5*k)*
      ((N n : ℝ)^((k : ℝ)/2-1)*D (Q n) (N n)+(N n : ℝ)^(-(31 : ℝ)*(k : ℝ)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hsum.const_mul (mixedOrderConstant ε^k*(k : ℝ)^(5*k))
  have hD : ∀ᶠ n : ℕ in atTop, D (Q n) (N n) ≤ 1/8 := by
    filter_upwards [hsmall.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/8)),
      hN.eventually (eventually_ge_atTop (2 : ℕ))] with n hn hn₂
    have hn₁ : (1 : ℝ) ≤ N n := by exact_mod_cast (show 1 ≤ N n by omega)
    have hk₂ : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have he : 1 ≤ (N n : ℝ)^((k : ℝ)/2-1) := Real.one_le_rpow hn₁ (by linarith)
    exact (le_mul_of_one_le_left (D_mem_unitInterval (Q n) (N n)).1 he).trans hn.le
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hscaled
  filter_upwards [hN.eventually (eventually_ge_atTop (2 : ℕ)), hD] with n hn hnD
  rw [Real.norm_eq_abs]
  exact scaledMixedMomentGap_growing (Q n) (hcal n) (hQ n) (hT n) hn hk
    (by omega) hjk hnD

/-- Lemma 5 for sequences of populations with arbitrary dimension growth. -/
theorem scaledMixedMomentGap_tendsto_zero {ε : ℝ} {k j : ℕ}
    (hk : 2 ≤ k) (hj : 2 ≤ j) (hjk : j ≤ k)
    (T : ℕ → ℕ) (hT : ∀ n, 0 < T n)
    (Q : ∀ n, Channel (T n)) (μ : ∀ n, Fin (T n) → ℝ)
    (hQ : ∀ n, PureLDP (Q n) ε) (hcal : ∀ n, Calibrated (Q n) (μ n))
    (hsmall : Tendsto (fun n : ℕ => (n : ℝ)^((k : ℝ)/2-1)*D (Q n) n) atTop (𝓝 0)) :
    Tendsto (fun n => scaledMixedMomentGap (Q n) (μ n) j) atTop (𝓝 0) :=
  scaledMixedMomentGap_tendsto_zero_along hk hj hjk id tendsto_id T hT Q μ hQ hcal hsmall

/-- The paper's little-o hypothesis along arbitrary divergent sample counts. -/
theorem lemma5_mixed_moments_along {ε : ℝ} {k j : ℕ}
    (hk : 2 ≤ k) (hj : 2 ≤ j) (hjk : j ≤ k)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (T : ℕ → ℕ) (hT : ∀ n, 0 < T n)
    (Q : ∀ n, Channel (T n)) (μ : ∀ n, Fin (T n) → ℝ)
    (hQ : ∀ n, PureLDP (Q n) ε) (hcal : ∀ n, Calibrated (Q n) (μ n))
    (hsmall : (fun n : ℕ => D (Q n) (N n)) =o[atTop]
      (fun n : ℕ => (N n : ℝ)^(1-(k : ℝ)/2))) :
    Tendsto (fun n => scaledMixedMomentGap (Q n) (μ n) j) atTop (𝓝 0) := by
  apply scaledMixedMomentGap_tendsto_zero_along hk hj hjk N hN T hT Q μ hQ hcal
  refine hsmall.tendsto_div_nhds_zero.congr' ?_
  filter_upwards [hN.eventually (eventually_ge_atTop (1 : ℕ))] with n hn
  have hn₀ : 0 < (N n : ℝ) := by exact_mod_cast (show 0 < N n by omega)
  change D (Q n) (N n) / (N n : ℝ)^(1-(k : ℝ)/2) = _
  rw [div_eq_mul_inv, ← Real.rpow_neg hn₀.le, neg_sub, mul_comm]

/-- Lemma 5 with the paper's little-o hypothesis. -/
theorem lemma5_mixed_moments {ε : ℝ} {k j : ℕ}
    (hk : 2 ≤ k) (hj : 2 ≤ j) (hjk : j ≤ k)
    (T : ℕ → ℕ) (hT : ∀ n, 0 < T n)
    (Q : ∀ n, Channel (T n)) (μ : ∀ n, Fin (T n) → ℝ)
    (hQ : ∀ n, PureLDP (Q n) ε) (hcal : ∀ n, Calibrated (Q n) (μ n))
    (hsmall : (fun n : ℕ => D (Q n) n) =o[atTop]
      (fun n : ℕ => (n : ℝ)^(1-(k : ℝ)/2))) :
    Tendsto (fun n => scaledMixedMomentGap (Q n) (μ n) j) atTop (𝓝 0) :=
  lemma5_mixed_moments_along hk hj hjk id tendsto_id T hT Q μ hQ hcal hsmall

end Paper
