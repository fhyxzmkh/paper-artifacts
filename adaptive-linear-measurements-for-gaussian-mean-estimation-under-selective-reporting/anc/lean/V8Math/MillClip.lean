import V8Math.MillVariance

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def millGood (n : ℕ) := {y | |pilotZ n 0.012 y| ≤ 2.25}
theorem millGood_meas (n : ℕ) : MeasurableSet (millGood n) :=
  measurableSet_le (continuous_abs.measurable.comp (pilotZ_meas n 0.012)) measurable_const

variable {n : ℕ} {h : ℝ → ℝ}

theorem mill_bad (hp : MillPilot n) (hh : BandShape h) :
    (pilotLaw n 0.012 h).real (millGood n)ᶜ ≤
      2*exp (-1.25^2*n*millUnit^2/2.05) := by
  let _ := hh.prob mill_band
  have hs : (millGood n)ᶜ ⊆ {y | 1.25 ≤ |pilotZ n 0.012 y-shapeBias h|} := by
    intro y hy
    have ht := lt_of_not_ge (show ¬ |pilotZ n 0.012 y| ≤ 2.25 from hy)
    change 1.25 ≤ |pilotZ n 0.012 y-shapeBias h|
    linarith only [ht,hh.bias_bound,abs_sub_abs_le_abs_sub (pilotZ n 0.012 y) (shapeBias h)]
  have hh' := mill_pilot_tail hp hh (by norm_num : (0:ℝ) ≤ 1.25)
  have hn := hp.npos
  have hb := biasUnit_pos
  apply ((measureReal_mono hs).trans hh').trans
  apply le_of_eq
  unfold millVar pilotScale millUnit
  congr 2
  field_simp
  ring

theorem mill_exp_small (hp : MillPilot n) :
    exp (-1.25^2*n*millUnit^2/2.05) ≤ exp (-69) := by
  have h₁ : (999700:ℝ) ≤ n := by exact_mod_cast hp.size
  have h₂ := mul_le_mul h₁ millUnit_sq.1 (by norm_num) (Nat.cast_nonneg n)
  rw [exp_le_exp,div_le_iff₀ (by norm_num : (0:ℝ) < 2.05)]
  linarith only [h₂]

theorem mill_clipped_tail (hp : MillPilot n) (hh : BandShape h) :
    4*(pilotLaw n 0.012 h).real (millGood n)ᶜ / millUnit^2 < 1/10^20 := by
  have ht := (mill_bad hp hh).trans (mul_le_mul_of_nonneg_left (mill_exp_small hp) (by norm_num))
  have hx : (2.7:ℝ)^69 ≤ exp 69 := by
    calc
      _ ≤ (exp 1)^69 := pow_le_pow_left₀ (by norm_num)
        (by linarith only [Real.exp_one_gt_d9]) _
      _ = _ := by rw [← Real.exp_natCast_mul];norm_num
  have h₀ := millUnit_pos
  have hu := inv_anti₀ (by norm_num : (0:ℝ) < 2.7^69) hx
  rw [Real.exp_neg] at ht
  rw [div_lt_iff₀ (sq_pos_of_pos h₀)]
  linarith only [ht,hu,millUnit_sq.1]

end
end V8.RealModel
