import V8Math.ShapeReflect
import V8Math.TailParts
import V8Math.OddTailBounds
import V8Math.MillReduction
import V8Math.SignSeries

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def millRamp (d y : ℝ) := max (-1) (min 1 (y/d))
def millBeta (d : ℝ) := ∫ z, z * millRamp d z ∂standardG
def millJ (d : ℝ) := 1-d^2/6+d^4/40-d^6/336
def millQ (d : ℝ) := 1-capBiasUnit*d*(2/3-d^2/15)
def millY (ε d : ℝ) := ε^2*millQ d-(capBiasUnit*ε)^2*millJ d^2+ε^4/(6*(1-ε^2))

theorem millRamp_meas (d : ℝ) : Measurable (millRamp d) := by unfold millRamp; fun_prop

theorem millRamp_bound (d y : ℝ) : |millRamp d y| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem millRamp_odd (d y : ℝ) : millRamp d (-y) = -millRamp d y := by
  unfold millRamp
  rw [neg_div]
  rcases le_total 1 (y/d) with h|h
  · rw [min_eq_left h,min_eq_right (by linarith : -(y/d) ≤ 1),
      max_eq_left (by linarith : -(y/d) ≤ -1),max_eq_right (by norm_num : (-1:ℝ) ≤ 1)]
  rw [min_eq_right h]
  rcases le_total (-1) (y/d) with k|k
  · rw [min_eq_right (by linarith : -(y/d) ≤ 1),max_eq_right (by linarith : -1 ≤ -(y/d)),
      max_eq_right k]
  rw [min_eq_left (by linarith : 1 ≤ -(y/d)),max_eq_left k,
    max_eq_right (by norm_num : (-1:ℝ) ≤ 1),neg_neg]

theorem normal_odd_mean {g : ℝ → ℝ} (ho : ∀ x, g (-x) = -g x) :
    (∫ x, g x ∂standardG) = 0 := by
  have he := standardG_neg_preserve.integral_comp' g
  change (∫ x, g (-x) ∂standardG) = _ at he
  simp_rw [ho,integral_neg] at he
  linarith

theorem millRamp_shape (d : ℝ) : BandShape (millRamp d) :=
  ⟨millRamp_meas d,millRamp_bound d,normal_odd_mean (millRamp_odd d)⟩

variable {d : ℝ}
theorem millRamp_high (hd : 0 < d) {z : ℝ} (hz : d ≤ z) : millRamp d z = 1 := by
  unfold millRamp
  rw [min_eq_left ((le_div_iff₀ hd).mpr (by linarith)),max_eq_right (by norm_num : (-1:ℝ) ≤ 1)]

theorem millRamp_mid (hd : 0 < d) {z : ℝ} (hz : |z| ≤ d) : millRamp d z = z/d := by
  obtain ⟨hl,hh⟩ := abs_le.mp hz
  unfold millRamp
  rw [min_eq_right ((div_le_iff₀ hd).mpr (by linarith)),
    max_eq_right ((le_div_iff₀ hd).mpr (by linarith))]

end
end V8.RealModel
