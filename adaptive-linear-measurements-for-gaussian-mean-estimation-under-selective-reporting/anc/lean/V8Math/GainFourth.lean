import V8Math.GainScalar
import V8Math.GainFixed

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def rawScoreFourth := 1+2*capBiasUnit^2-5*capBiasUnit^4

theorem raw_score_fourth : (∫ x, rawSignScore x^4 ∂standardG) = rawScoreFourth := by
  have hi : Integrable (fun y => y*signStep y) standardG :=
    standardG_memLp.integrable_mul signStep_lp
  have hj : Integrable (fun y => y^3*signStep y) standardG :=
    sign_shape.uniform.mul_integrable signStep_meas std_fourLp.int_cube
  have he : (fun x => rawSignScore x^4) =ᵐ[standardG] fun x =>
      capBiasUnit^4*x^4+(-4*capBiasUnit^3)*(x^3*signStep x)+
      (6*capBiasUnit^2)*x^2+(-4*capBiasUnit)*(x*signStep x)+1 := by
    filter_upwards [normal_avoid 0] with x hx
    rcases lt_or_gt_of_ne hx with h|h
    · simp only [rawSignScore,signStep,ite_eq_right h.not_gt,ite_eq_left h]
      ring
    · simp only [rawSignScore,signStep,ite_eq_left h]
      ring
  rw [integral_congr_ae he,integral_five (std_fourLp.int_four.const_mul _)
    (hj.const_mul _) (standardG_memLp.integrable_sq.const_mul _) (hi.const_mul _) (integrable_const _),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,standardG_fourth,
    signStep_third,standardG_second,signStep_first,integral_const,probReal_univ,one_smul,rawScoreFourth]
  ring

theorem raw_fourth_bounds : rawScoreFourth ≤ 0.25 ∧
    3*rawScoreFourth + 18*signVariance^2 ≤ 4 := by
  obtain ⟨hl,hu,_⟩ := biasUnit_bounds
  have ht := pow_le_pow_left₀ (by norm_num) hl 2
  have hh : (0:ℝ) ≤ signVariance := by linarith [signVariance_lower]
  have hb : signVariance ≤ 0.364 := by unfold signVariance;linarith
  unfold rawScoreFourth
  constructor <;> linarith [pow_le_pow_left₀ hh hb 2]

def gainPair (p : ℝ × ℝ) := rawSignScore p.1 + rawSignScore p.2
def gainFull (p : Group3) := rawSignScore p.1 + rawSignScore p.2.1 + rawSignScore p.2.2

theorem gainPair_four : FourthLp gainPair planeG :=
  (raw_score_fourLp.comp measurePreserving_fst).add (raw_score_fourLp.comp measurePreserving_snd)

theorem gainFull_four : FourthLp gainFull groupG :=
  (gainPair_four.comp groupLeft_preserving).add (raw_score_fourLp.comp groupRight_preserving)

theorem gainPair_two : (∫ p, gainPair p^2 ∂planeG) = 2*signVariance := by
  unfold gainPair
  rw [independent_square rawSignScore_lp rawSignScore_lp rawSignScore_mean,
    raw_score_second,two_mul]

theorem gainPair_fourth :
    (∫ p, gainPair p^4 ∂planeG) = 2*rawScoreFourth+6*signVariance^2 := by
  unfold gainPair
  rw [independent_fourth raw_score_fourLp raw_score_fourLp rawSignScore_mean raw_score_cube,
    raw_score_second,raw_score_fourth]
  ring

theorem gainFull_fourth : (∫ p, gainFull p^4 ∂groupG) ≤ 4 := by
  have hm : Measurable (fun p => gainFull p^4) := by
    have h := rawSignScore_meas
    unfold gainFull
    fun_prop
  rw [preserved_integral (measurePreserving_prodAssoc standardG standardG standardG) hm]
  change (∫ p, (gainPair p.1+rawSignScore p.2)^4 ∂planeG.prod standardG) ≤ _
  rw [independent_fourth gainPair_four raw_score_fourLp rawSignScore_mean raw_score_cube,
    gainPair_fourth,gainPair_two,raw_score_second,raw_score_fourth]
  linarith [raw_fourth_bounds.2]

end
end V8.RealModel
