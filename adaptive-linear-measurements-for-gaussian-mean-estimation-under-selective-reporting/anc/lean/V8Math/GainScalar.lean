import V8Math.GainDelta
import V8Math.GroupSwitch
import V8Math.TailMixed
import V8Math.TailParts

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem raw_score_fourLp : FourthLp rawSignScore standardG := by
  have hs : FourthLp signStep standardG :=
    FourthLp.of_bound ⟨1,zero_le_one,signStep_bound⟩ signStep_meas
  simpa only [neg_one_mul,← sub_eq_add_neg,rawSignScore] using!
    (std_fourLp.scale capBiasUnit).add (hs.scale (-1))

theorem raw_score_odd (x : ℝ) : rawSignScore (-x) = -rawSignScore x := by
  rw [rawSignScore,rawSignScore,signStep_odd]
  ring

theorem raw_score_cube : (∫ x, rawSignScore x^3 ∂standardG) = 0 := by
  apply integral_odd_standardG (rawSignScore_meas.pow_const 3)
  intro x
  simp [raw_score_odd]
  ring

theorem raw_score_second : (∫ x, rawSignScore x^2 ∂standardG) = signVariance := by
  have hi : Integrable (fun y => y*signStep y) standardG :=
    standardG_memLp.integrable_mul signStep_lp
  have hj : Integrable (fun y => capBiasUnit^2*y^2-2*capBiasUnit*(y*signStep y)) standardG :=
    (standardG_memLp.integrable_sq.const_mul _).sub (hi.const_mul _)
  have he : (fun x => rawSignScore x^2) =ᵐ[standardG]
      fun x => capBiasUnit^2*x^2-2*capBiasUnit*(x*signStep x)+1 := by
    filter_upwards [normal_avoid 0] with x hx
    rw [rawSignScore]
    linarith only [signStep_sq hx]
  rw [integral_congr_ae he,integral_add hj (integrable_const _),
    integral_sub (standardG_memLp.integrable_sq.const_mul _) (hi.const_mul _),
    integral_const_mul,integral_const_mul,standardG_second,signStep_first,
    integral_const,probReal_univ,one_smul,signVariance]
  ring

theorem standard_upper_cube (a : ℝ) :
    (∫ x in Ioi a, x^3 ∂standardG) = (a^2+2)*phi a := by
  have hi : Integrable (fun x => -(x^2+2)) standardG :=
    (standardG_memLp.integrable_sq.add (integrable_const _)).neg
  have h := gaussian_upper_parts hi std_fourLp.int_cube (fun x => by
    convert (((hasDerivAt_id' x).pow 2).add_const 2).neg using 1
    norm_num
    ring) a
  exact h.trans (by ring)

theorem signStep_third : (∫ x, x^3*signStep x ∂standardG) = 2*capBiasUnit := by
  have he (x : ℝ) : x^3*signStep x = 2 * (Ioi (0:ℝ)).indicator (fun y => y^3) x - x^3 := by
    rcases lt_trichotomy x 0 with h|h|h
    · simp [signStep,not_lt.mpr h.le,h]
    · simp [h]
    · simp [signStep,h];ring
  have h0 : (∫ x, x^3 ∂standardG) = 0 := by
    apply integral_odd_standardG (measurable_id'.pow_const 3)
    intro x
    ring
  have hi : Integrable (fun x => x^3) standardG := std_fourLp.int_cube
  simp_rw [he]
  rw [integral_sub ((hi.indicator measurableSet_Ioi).const_mul 2) hi,
    integral_const_mul,integral_indicator measurableSet_Ioi,standard_upper_cube,h0]
  linarith [capBiasUnit_density]

end
end V8.RealModel
