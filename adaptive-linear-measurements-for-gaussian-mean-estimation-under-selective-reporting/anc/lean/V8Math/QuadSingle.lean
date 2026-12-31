import V8Math.QuadSplit

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def quadSlope : ℝ := capBiasUnit-1/0.038

def quadSingle (j : ℕ) (t : ℝ) :=
  (quadFull j capBiasUnit (1-capBiasUnit*t) -
    quadTail j capBiasUnit (1-capBiasUnit*t) (t-0.038))*(1-0.012)
  + quadSpan j quadSlope (-quadSlope*t) (t-0.038) 0*(1-0.012)
  + quadSpan j quadSlope (-quadSlope*t) 0 (t+0.038)*(1+0.012)
  + quadTail j capBiasUnit (-1-capBiasUnit*t) (t+0.038)*(1+0.012)

abbrev quadLaw := shapeLaw 0.012 signStep
abbrev quadFactor := shapeWeight 0.012 signStep

theorem quad_prob : IsProbabilityMeasure quadLaw := sign_shape.prob (by norm_num)

theorem quad_factor_pos {x : ℝ} (hx : 0 < x) : quadFactor x = 1+0.012 := by
  simp [quadFactor,shapeWeight,signStep,hx]

theorem quad_factor_neg {x : ℝ} (hx : x < 0) : quadFactor x = 1-0.012 := by
  simp [quadFactor,shapeWeight,signStep,hx,hx.not_gt,sub_eq_add_neg]

theorem quad_far_left {t x : ℝ} (hx : x ≤ t-0.038) :
    millSpare t x = capBiasUnit*x+(1-capBiasUnit*t) := by
  have he := millRamp_high (by norm_num : (0:ℝ) < 0.038) (z := -(x-t)) (by linarith)
  rw [millRamp_odd] at he
  rw [millSpare,millScore];linarith only [he]

theorem quad_far_right {t x : ℝ} (hx : t+0.038 ≤ x) :
    millSpare t x = capBiasUnit*x+(-1-capBiasUnit*t) := by
  rw [millSpare,millScore,millRamp_high (by norm_num) (by linarith)]
  ring

theorem quad_near {t x : ℝ} (hl : t-0.038 ≤ x) (hr : x ≤ t+0.038) :
    millSpare t x = quadSlope*x+ -quadSlope*t := by
  rw [millSpare,millScore,millRamp_mid (by norm_num) (abs_le.mpr ⟨by linarith,by linarith⟩),
    quadSlope]
  ring

theorem quad_single {j : ℕ} (hj : j = 1 ∨ j = 2) {t : ℝ} (ht : |t| ≤ 0.022) :
    (∫ x, millSpare t x^j ∂quadLaw) = quadSingle j t := by
  have hm := millScore_lp (measurable_id'.sub_const t) (standardG_memLp.sub (memLp_const t))
  have hi : Integrable (fun x => millSpare t x^j) standardG := by
    rcases hj with h|h <;> subst j
    · simp only [pow_one]; exact hm.integrable (by norm_num)
    exact hm.integrable_sq
  have hu := (sign_shape.weightBound 0.012).mul_integrable (sign_shape.weightMeas _) hi
  obtain ⟨htl,htr⟩ := abs_le.mp ht
  have hl : t-0.038 < 0 := by linarith
  have hr : 0 < t+0.038 := by linarith
  rw [sign_shape.integral (by norm_num),quad_divide hu (t-0.038),quad_break hu hl.le,
    quad_break hu hr.le,quadSingle,← quad_below hj,← quad_span hj _ _ hl.le,
    ← quad_span hj _ _ hr.le,← quad_tail hj,← add_assoc,← add_assoc]
  simp only [← show quadFactor = shapeWeight 0.012 signStep from rfl]
  congr 1
  · congr 1
    · congr 1
      · apply quad_scale measurableSet_Iic
        intro x hx _
        rw [quad_far_left hx,quad_factor_neg (lt_of_le_of_lt hx hl)]
      apply quad_scale measurableSet_Ioc
      intro x hx hn
      rw [quad_near hx.1.le (hx.2.trans hr.le),quad_factor_neg (lt_of_le_of_ne hx.2 hn)]
    apply quad_scale measurableSet_Ioc
    intro x hx _
    rw [quad_near (hl.trans hx.1).le hx.2,quad_factor_pos hx.1]
  apply quad_scale measurableSet_Ioi
  intro x hx _
  rw [quad_far_right (le_of_lt hx),quad_factor_pos (hr.trans hx)]

end
end V8.RealModel
