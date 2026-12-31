import V8Math.WitnessLog

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace ThreePiece

private theorem corners {x y a b c d : ℝ} (hx : a < x ∧ x < b)
    (hy : c < y ∧ y < d) (ha : 0 < a) (hc : 0 < c) :
    a*c ≤ x*y ∧ x*y ≤ b*d := by
  have h₁ := ha.trans hx.1
  have h₂ := hc.trans hy.1
  obtain ⟨hl,hu⟩ := hx
  obtain ⟨kl,ku⟩ := hy
  constructor <;> gcongr
  linarith

theorem divergence_bounds : 0.000723 < divergence ∧ divergence < 0.000724 := by
  obtain ⟨d₁,d₂⟩ := outside_bounds
  obtain ⟨u₁,u₂⟩ := logRight
  obtain ⟨v₁,v₂⟩ := logVariance
  obtain ⟨m₁,m₂⟩ := tailFirst_bounds
  obtain ⟨w₁,w₂⟩ := tailSecond_bounds
  obtain ⟨a₁,a₂⟩ := corners
    (show 0.8775064663 < 1-outside ∧ 1-outside < 0.8775064670 by constructor <;> linarith)
    logFactor (by norm_num) (by norm_num)
  obtain ⟨b₁,b₂⟩ := corners left_bounds logLeft (by norm_num) (by norm_num)
  obtain ⟨c₁,c₂⟩ := corners right_bounds
    (show 0.69314717 < -Real.log 0.5 ∧ -Real.log 0.5 < 0.69314719 by constructor <;> linarith)
    (by norm_num) (by norm_num)
  obtain ⟨e₁,e₂⟩ := corners outside_bounds
    (show 0.16257068 < 0.3^2-Real.log 0.93 ∧ 0.3^2-Real.log 0.93 < 0.16257070 by
      constructor <;> linarith) (by norm_num) (by norm_num)
  obtain ⟨f₁,f₂⟩ := corners bias_bounds bias_bounds (by norm_num) (by norm_num)
  unfold divergence
  norm_num at *
  constructor <;> linarith

theorem interval_table :
    0.1224935 < outside ∧ outside < 0.1224936 ∧
    1.0037030 < factor ∧ factor < 1.0037031 ∧
    -0.1105039 < tailFirst ∧ tailFirst < -0.1105037 ∧
    0.4165231 < tailSecond ∧ tailSecond < 0.4165232 ∧
    0.0225845 < bias ∧ bias < 0.0225846 ∧
    1.4781 < ratio (-1.2) ∧ ratio (-1.2) < 1.4782 ∧
    0.5139 < ratio 2 ∧ ratio 2 < 0.5141 ∧
    0.000723 < divergence ∧ divergence < 0.000724 := by
  refine ⟨?_,?_,?_,?_,?_,?_,tailSecond_bounds.1,tailSecond_bounds.2,bias_bounds.1,
    bias_bounds.2,ratio_left.1,ratio_left.2,ratio_right.1,ratio_right.2,divergence_bounds⟩
  all_goals linarith [outside_bounds.1,outside_bounds.2,factor_bounds.1,factor_bounds.2,
    tailFirst_bounds.1,tailFirst_bounds.2]

theorem numeric_floor : (0.277:ℝ)^2*(1-200*0.00074) = 0.065373108 ∧
    (0.065:ℝ) < 0.065373108 := by norm_num

end ThreePiece

end
end V8.RealModel
