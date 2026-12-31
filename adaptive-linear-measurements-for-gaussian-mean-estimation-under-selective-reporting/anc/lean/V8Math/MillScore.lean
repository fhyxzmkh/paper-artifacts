import V8Math.MillTransfer
import V8Math.SquareCosts

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem millRamp_mono {c : ℝ} (hc : 0 < c) : Monotone (millRamp c) :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right h hc.le))

theorem millScore_smaller (x : ℝ) : |millScore x| ≤ |rawSignScore x| := by
  have h (y : ℝ) (hy : 0 < y) : |millScore y| ≤ |rawSignScore y| := by
    rw [millScore,rawSignScore,show signStep y = 1 by simp [signStep,hy]]
    rcases le_total 0.038 y with hl|hl
    · rw [millRamp_high (by norm_num) hl]
    rw [millRamp_mid (by norm_num) (by rwa [abs_of_pos hy])]
    have hb := mul_le_mul_of_nonneg_right biasUnit_bounds.2.2.2 hy.le
    have h₁ : y ≤ y/0.038 := (le_div_iff₀ (by norm_num)).mpr (by linarith)
    have h₂ : y/0.038 ≤ 1 := (div_le_iff₀ (by norm_num)).mpr (by linarith)
    rw [abs_of_nonpos (by linarith : capBiasUnit*y-y/0.038 ≤ 0),
        abs_of_nonpos (by linarith : capBiasUnit*y-1 ≤ 0)]
    linarith
  rcases lt_trichotomy x 0 with h₁|h₁|h₁
  · have hy := h (-x) (neg_pos.mpr h₁)
    rw [millScore_odd,abs_neg,rawSignScore,signStep_odd,mul_neg,neg_sub_neg,abs_sub_comm] at hy
    exact hy
  · subst x;norm_num [millScore,millRamp,rawSignScore,signStep]
  exact h x h₁

theorem millScore_lip (x y : ℝ) : |millScore x-millScore y| ≤ (1/0.038)*|x-y| := by
  have h (x y : ℝ) (hy : y ≤ x) : |millScore x-millScore y| ≤ (1/0.038)*|x-y| := by
    have hm := millRamp_mono (by norm_num : (0:ℝ) < 0.038) hy
    have ht := millRamp_lip (by norm_num : (0:ℝ) < 0.038) x y
    have ha := sub_nonneg.mpr hy
    have hb := mul_le_mul_of_nonneg_right biasUnit_upper ha
    have hc := mul_nonneg biasUnit_pos.le ha
    rw [abs_of_nonneg (sub_nonneg.mpr hm),abs_of_nonneg ha] at ht
    rw [abs_of_nonneg ha,millScore,millScore,abs_le,div_mul_eq_mul_div,one_mul]
    have hu : x-y ≤ (x-y)/0.038 := (le_div_iff₀ (by norm_num)).mpr (by linarith)
    constructor <;> linarith
  rcases le_total y x with hh|hh
  · exact h x y hh
  rw [abs_sub_comm,abs_sub_comm x y]
  exact h y x hh

theorem millScore_local {x : ℝ} (hx : |x| ≤ 10.022) : |millScore x| ≤ 7.02 := by
  apply (millScore_smaller x).trans
  have hl := biasUnit_pos
  have hu := (mul_le_mul biasUnit_upper hx (abs_nonneg _) (by norm_num))
  unfold rawSignScore
  rcases lt_trichotomy x 0 with h|h|h
  · rw [abs_of_neg h] at hu
    rw [show signStep x = -1 by simp [signStep,h,not_lt.mpr h.le],abs_le]
    constructor <;> nlinarith
  · subst x;norm_num [signStep]
  rw [abs_of_pos h] at hu
  rw [show signStep x = 1 by simp [signStep,h],abs_le]
  constructor <;> nlinarith

end
end V8.RealModel
