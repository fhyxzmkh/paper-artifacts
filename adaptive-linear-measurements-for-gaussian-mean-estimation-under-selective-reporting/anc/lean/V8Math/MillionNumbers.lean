import V8Math.CapGap

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem capBias_tight :
    0.63661977236758 < capBiasUnit^2 ∧ capBiasUnit^2 < 0.63661977236759 := by
  have hv : capBiasUnit^2 = 2/π := Real.sq_sqrt (by positivity)
  rw [hv,lt_div_iff₀ Real.pi_pos,div_lt_iff₀ Real.pi_pos]
  constructor
  · linarith only [Real.pi_lt_d20]
  · linarith only [Real.pi_gt_d20]

theorem million_upper_numeric :
    capU 1000000 0.01 < 1.01559818*capSquare 0.01 ∧
    1.01559818*capSquare 0.01 < 0.000064655 := by
  unfold capU capScale capSquare
  constructor <;> linarith only [capBias_tight.1,capBias_tight.2]

theorem million_lower_numeric :
    0.000064655 < 1.01559962*capSquare 0.01 ∧
    1.01559962*capSquare 0.01 < capL 18 1000000 0.01 100 := by
  have hr : (10:ℝ) ≤ √100 := Real.le_sqrt (by norm_num) (by norm_num) |>.mpr (by norm_num)
  have hx : capCrossCost 0.01 100 ≤ 0.022660 :=
    (cap_cross_cost (by norm_num) le_rfl (by norm_num) hr).trans (by norm_num)
  have hz : 0 ≤ capScale 0.01 := by unfold capScale;positivity
  have hh := mul_le_mul_of_nonneg_left hx hz
  have hd : capExcess 18 0.01 < 0.0001027600 := by norm_num [capExcess,capPert]
  have h₀ : 0 ≤ capSquare 0.01 := by unfold capSquare;positivity
  have ha := mul_le_mul_of_nonneg_left hd.le h₀
  unfold capL capMeanCost capScale capSquare at *
  constructor <;> linarith only [capBias_tight.1,capBias_tight.2,hh,ha]

theorem million_relaxed_numeric :
    capSquare 0.01 + (1+0.01)/1000000 < 0.000064655*(1+0.027/100) := by
  unfold capSquare
  linarith only [capBias_tight.2]

end
end V8.RealModel
