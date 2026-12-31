import V8Math.MillSimple

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem mill_y_100 : millY 0.012 0.021 ≤ 0.00005073523 := by
  unfold millY millJ millQ
  linarith only [biasUnit_bounds.2.2.1,biasUnit_bounds.1]

theorem mill_simple_numeric :
    1.00040043 < millSimple 1000000 202 (millWidth 100) := by
  have h₁ : 0.989606 < millJ 0.021^2*(1-202*millY 0.012 0.021) := by
    unfold millJ
    linarith only [mill_y_100]
  have h₂ : 0.010794434 < (1-millUnit^2-202*millY 0.012 0.021)/(millUnit^2*(1000000+100)) := by
    have h := millUnit_pos
    rw [lt_div_iff₀ (by positivity)]
    linarith only [millUnit_sq.2,mill_y_100]
  rw [millSimple,show millWidth 100 = 0.021 by norm_num [millWidth]]
  push_cast
  linarith only [h₁,h₂]

theorem mill_fixed_202 :
    1.00040043 < fixedMinimax 1000000 202 0.012 / millUnit^2 :=
  mill_simple_numeric.trans (mill_simple _ (by norm_num) (mill_width_pos (by norm_num)))

end
end V8.RealModel
