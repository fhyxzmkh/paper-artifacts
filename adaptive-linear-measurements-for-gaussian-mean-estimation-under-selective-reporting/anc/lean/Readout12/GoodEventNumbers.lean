import Readout12.Setup
import V8Math.GaussianParts

open Real
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace V8.RealModel.Readout12

noncomputable section

def readoutPilotTail : ℝ := 2*exp (-((pilotCount:ℝ)*0.03^2/9))
def readoutContrastTail : ℝ := (groupCount:ℝ)*(1+epsilon)^4*(2*phi 8/8)
def readoutWeightTail : ℝ := 2*exp (-2*(groupCount:ℝ)*0.106^2/1.6^2)
def readoutWeightLowTail : ℝ := exp (-2*(groupCount:ℝ)*0.092^2/1.274^2)
def readoutWeightHighTail : ℝ := exp (-2*(groupCount:ℝ)*0.10^2/1.274^2)
def readoutTotalTail : ℝ := exp (-(groupCount:ℝ)/10)

def readoutBadBound : ℝ :=
  readoutPilotTail + readoutContrastTail + readoutWeightTail +
    readoutWeightLowTail + readoutWeightHighTail + readoutTotalTail

private theorem readout_exp_neg_bound (m : ℕ) {r t : ℝ} (hr : 0 ≤ r) (ht : (m:ℝ)+r ≤ t) :
    exp (-t) ≤ 1 / ((2.718:ℝ)^m * (1+r+r^2/2+r^3/6+r^4/24)) := by
  have hs := Real.sum_le_exp_of_nonneg hr 5
  have hR : 1+r+r^2/2+r^3/6+r^4/24 ≤ exp r := by
    convert hs using 1
    norm_num [Finset.sum_range_succ]
  have hM := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
    (show (2.718:ℝ) ≤ exp 1 by linarith only [Real.exp_one_gt_d9]) m
  rw [← exp_natCast_mul, mul_one] at hM
  rw [exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  calc
    _ ≤ exp (m:ℝ) * exp r := mul_le_mul hM hR (by positivity) (by positivity)
    _ = exp ((m:ℝ)+r) := (exp_add _ _).symm
    _ ≤ exp t := exp_le_exp.mpr ht

theorem readout_phi_eight_le : phi 8 ≤ 0.4 * exp (-32) := by
  have h := tailSlope_eq (8:ℝ)
  norm_num [tailSlope] at h
  have hb : capBiasUnit ≤ 0.8 := by
    apply (sq_le_sq₀ biasUnit_pos.le (by norm_num)).mp
    linarith only [biasUnit_bounds.2.1]
  have he := mul_le_mul_of_nonneg_right hb (exp_pos (-32)).le
  linarith only [h,he]

private theorem pilot_number : readoutPilotTail < (1:ℝ)/10^20 := by
  have harg : (50:ℝ)+0 ≤ (pilotCount:ℝ)*0.03^2/9 := by
    norm_num [pilotCount, sampleSize, groupCount]
  unfold readoutPilotTail
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (readout_exp_neg_bound 50 (by norm_num) harg)
    (by norm_num : (0:ℝ) ≤ 2))
  norm_num

private theorem contrast_number : readoutContrastTail < 3.91e-12 := by
  unfold readoutContrastTail
  have hφ : 2*phi 8/8 ≤ 0.1*exp (-32) := by linarith only [readout_phi_eight_le]
  have he := (mul_le_mul_of_nonneg_left
    (readout_exp_neg_bound 32 (r := 0) (by norm_num) (by norm_num : (32:ℝ)+0 ≤ 32))
    (by norm_num : (0:ℝ) ≤ 0.1))
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hφ.trans he)
    (by norm_num [groupCount, epsilon]))
  norm_num [groupCount, epsilon]

private theorem weight_number : readoutWeightTail < 1.796e-11 := by
  have harg : (25:ℝ)+0.439 ≤ 2*(groupCount:ℝ)*0.106^2/1.6^2 := by norm_num [groupCount]
  have he : -2*(groupCount:ℝ)*0.106^2/1.6^2 = -(2*(groupCount:ℝ)*0.106^2/1.6^2) := by ring
  unfold readoutWeightTail
  rw [he]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (readout_exp_neg_bound 25 (by norm_num) harg)
    (by norm_num : (0:ℝ) ≤ 2))
  norm_num

private theorem weight_low_number : readoutWeightLowTail < 1e-13 := by
  have harg : (30:ℝ)+0 ≤ 2*(groupCount:ℝ)*0.092^2/1.274^2 := by norm_num [groupCount]
  have he : -2*(groupCount:ℝ)*0.092^2/1.274^2 = -(2*(groupCount:ℝ)*0.092^2/1.274^2) := by ring
  unfold readoutWeightLowTail
  rw [he]
  apply lt_of_le_of_lt (readout_exp_neg_bound 30 (by norm_num) harg)
  norm_num

private theorem weight_high_number : readoutWeightHighTail < 1e-15 := by
  have harg : (35:ℝ)+0 ≤ 2*(groupCount:ℝ)*0.10^2/1.274^2 := by norm_num [groupCount]
  have he : -2*(groupCount:ℝ)*0.10^2/1.274^2 = -(2*(groupCount:ℝ)*0.10^2/1.274^2) := by ring
  unfold readoutWeightHighTail
  rw [he]
  apply lt_of_le_of_lt (readout_exp_neg_bound 35 (by norm_num) harg)
  norm_num

private theorem total_number : readoutTotalTail < (1:ℝ)/10^20 := by
  have harg : (50:ℝ)+0 ≤ (groupCount:ℝ)/10 := by norm_num [groupCount]
  unfold readoutTotalTail
  rw [neg_div]
  apply lt_of_le_of_lt (readout_exp_neg_bound 50 (by norm_num) harg)
  norm_num

theorem readout_bad_bound_lt : readoutBadBound < 2.2e-11 := by
  unfold readoutBadBound
  linarith only [pilot_number, contrast_number, weight_number, weight_low_number,
    weight_high_number, total_number]

end

end V8.RealModel.Readout12
