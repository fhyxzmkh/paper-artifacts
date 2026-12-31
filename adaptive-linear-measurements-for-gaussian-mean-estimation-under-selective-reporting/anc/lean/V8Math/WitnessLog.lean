import V8Math.WitnessNumbers
import V8Math.ExponentialBox

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace ThreePiece

set_option maxRecDepth 5000

theorem logClo : 0.00369620 < Real.log 1.003703049 ∧ Real.log 1.003703049 < 0.00369623 := by
  have h := logOK_sound 1.003703049 (0.00369620) (0.00369623) (by decide +kernel)
  push_cast at h
  exact h

theorem logChi : 0.00369620 < Real.log 1.003703052 ∧ Real.log 1.003703052 < 0.00369623 := by
  have h := logOK_sound 1.003703052 (0.00369620) (0.00369623) (by decide +kernel)
  push_cast at h
  exact h

theorem logLeft : 0.40546510 < Real.log 1.5 ∧ Real.log 1.5 < 0.40546512 := by
  have h := logOK_sound 1.5 (0.40546510) (0.40546512) (by decide +kernel)
  push_cast at h
  exact h

theorem logRight : -0.69314719 < Real.log 0.5 ∧ Real.log 0.5 < -0.69314717 := by
  have h := logOK_sound 0.5 (-0.69314719) (-0.69314717) (by decide +kernel)
  push_cast at h
  exact h

theorem logVariance : -0.07257070 < Real.log 0.93 ∧ Real.log 0.93 < -0.07257068 := by
  have h := logOK_sound 0.93 (-0.07257070) (-0.07257068) (by decide +kernel)
  push_cast at h
  exact h

theorem logFactor : 0.00369620 < Real.log factor ∧ Real.log factor < 0.00369623 := by
  obtain ⟨ha,hb⟩ := factor_bounds
  exact ⟨logClo.1.trans (Real.log_lt_log (by norm_num) ha),
    (Real.log_lt_log (by linarith) hb).trans logChi.2⟩

theorem expLeft : 1.42021241 < Real.exp (logShape (-1.2)) ∧
    Real.exp (logShape (-1.2)) < 1.42021243 := by
  have h := expOK_sound (((-1.2)-0.3)^2/2-(-1.2)^2/(2*0.93)) 1.42021241 1.42021243
    (by decide +kernel)
  push_cast at h
  exact h

theorem expRight : 0.49384299 < Real.exp (logShape 2) ∧
    Real.exp (logShape 2) < 0.49384301 := by
  have h := expOK_sound ((2-0.3)^2/2-2^2/(2*0.93)) 0.49384299 0.49384301
    (by decide +kernel)
  push_cast at h
  exact h

theorem factor_pos : 0 < factor := by linarith [factor_bounds.1]
theorem sd_pos : 0 < witnessSD := by linarith [witnessSD_bounds.1]
theorem ratio_pos (x : ℝ) : 0 < ratio x :=
  mul_pos (div_pos factor_pos sd_pos) (Real.exp_pos _)

theorem ratio_left : 1.4781 < ratio (-1.2) ∧ ratio (-1.2) < 1.4782 := by
  have hp := sd_pos
  have hq := factor_pos
  obtain ⟨ha,hb⟩ := factor_bounds
  obtain ⟨hc,hd⟩ := witnessSD_bounds
  obtain ⟨he,hf⟩ := expLeft
  unfold ratio
  constructor
  · refine lt_of_lt_of_le ?_ (show 1.003703049/0.96436507609930*1.42021241 ≤ _ by gcongr)
    norm_num
  · refine lt_of_le_of_lt (show _ ≤ 1.003703052/0.96436507609929*1.42021243 by gcongr) ?_
    norm_num

theorem ratio_right : 0.5139 < ratio 2 ∧ ratio 2 < 0.5141 := by
  have hp := sd_pos
  have hq := factor_pos
  obtain ⟨ha,hb⟩ := factor_bounds
  obtain ⟨hc,hd⟩ := witnessSD_bounds
  obtain ⟨he,hf⟩ := expRight
  unfold ratio
  constructor
  · refine lt_of_lt_of_le ?_ (show 1.003703049/0.96436507609930*0.49384299 ≤ _ by gcongr)
    norm_num
  · refine lt_of_le_of_lt (show _ ≤ 1.003703052/0.96436507609929*0.49384301 by gcongr) ?_
    norm_num

theorem ratio_anti : StrictAntiOn ratio (Icc (-1.2:ℝ) 2) := by
  intro x hx y _ hxy
  apply mul_lt_mul_of_pos_left _ (div_pos factor_pos sd_pos)
  apply Real.exp_lt_exp.mpr
  unfold logShape
  have h := mul_pos (sub_pos.mpr hxy) (show 0 < 0.3 + (1/0.93 - 1)*(x+y)/2 by linarith [hx.1])
  apply sub_pos.mp
  convert h using 1
  norm_num
  ring

theorem ratio_band {x : ℝ} (hx : x ∈ Icc (-1.2:ℝ) 2) : ratio x ∈ Icc 0.513 1.479 := by
  have hl := ratio_anti.antitoneOn hx (right_mem_Icc.mpr (by norm_num)) hx.2
  have hu := ratio_anti.antitoneOn (left_mem_Icc.mpr (by norm_num)) hx hx.1
  exact ⟨by linarith [ratio_right.1],by linarith [ratio_left.2]⟩

end ThreePiece

end
end V8.RealModel
