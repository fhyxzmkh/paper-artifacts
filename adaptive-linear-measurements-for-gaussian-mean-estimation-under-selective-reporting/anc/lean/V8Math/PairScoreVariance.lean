import V8Math.CapLinear
import V8Math.OddTailMoments

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def halfNoise := √((1:ℝ)/2)
def pairScoreVariance := 4/3 - 4/π

theorem halfNoise_pos : 0 < halfNoise := by unfold halfNoise; positivity
theorem halfNoise_square : halfNoise ^ 2 = 1/2 := Real.sq_sqrt (by norm_num)
theorem halfNoise_rotation : halfNoise ^ 2 + halfNoise ^ 2 = 1 := by
  rw [halfNoise_square]
  norm_num

theorem signStep_lp : MemLp signStep 2 standardG :=
  MemLp.of_bound signStep_meas.aestronglyMeasurable 1 (ae_of_all _ fun y => by
    rw [Real.norm_eq_abs]; exact signStep_bound _)

theorem rawSignScore_mean : (∫ y, rawSignScore y ∂standardG) = 0 := by
  apply integral_odd_standardG rawSignScore_meas
  intro y
  rw [rawSignScore,rawSignScore,signStep_odd]
  ring

theorem rawSignScore_centered : (∫ y, y*rawSignScore y ∂standardG) = 0 := by
  have hi : Integrable (fun y => y*signStep y) standardG :=
    standardG_memLp.integrable_mul signStep_lp
  have e (y : ℝ) : y*rawSignScore y = capBiasUnit*y^2 - y*signStep y := by
    unfold rawSignScore
    ring
  simp_rw [e]
  rw [integral_sub (standardG_memLp.integrable_sq.const_mul _) hi,integral_const_mul,
    standardG_second,signStep_first,mul_one,sub_self]

theorem half_sign_eq : gaussianAverage halfNoise halfNoise signStep = oddGaussianTail := by
  funext x
  rw [gaussianAverage,shifted_sign_expectation _ halfNoise_pos,
    mul_div_cancel_left₀ _ halfNoise_pos.ne']

theorem half_raw_eq (x : ℝ) :
    gaussianAverage halfNoise halfNoise rawSignScore x =
      capBiasUnit*halfNoise*x - oddGaussianTail x := by
  rw [gaussianAverage,rawSignScore_expectation _ halfNoise_pos,
    mul_div_cancel_left₀ _ halfNoise_pos.ne',mul_assoc]

theorem oddGaussianTail_lp : MemLp oddGaussianTail 2 standardG :=
  half_sign_eq ▸ gaussianAverage_lp halfNoise_rotation signStep_lp

theorem oddGaussianTail_first :
    (∫ y, y*oddGaussianTail y ∂standardG) = halfNoise*capBiasUnit := by
  have h := normalCoeff_one (gaussianAverage_lp halfNoise_rotation signStep_lp)
  simp only [gaussianAverage_coeff halfNoise_rotation signStep_lp,normalCoeff_one signStep_lp,
    signStep_first,pow_one] at h
  rw [← half_sign_eq]
  exact h.symm

theorem pairScoreVariance_eq :
    4*(∫ y, (gaussianAverage halfNoise halfNoise rawSignScore y)^2 ∂standardG) =
      pairScoreVariance := by
  let y₀ := capBiasUnit * halfNoise
  have h1 : Integrable (fun y => y*oddGaussianTail y) standardG :=
    standardG_memLp.integrable_mul oddGaussianTail_lp
  have h2 : Integrable (fun y => y₀^2*y^2 + oddGaussianTail y^2) standardG :=
    (standardG_memLp.integrable_sq.const_mul _).add oddGaussianTail_lp.integrable_sq
  have e (y : ℝ) : gaussianAverage halfNoise halfNoise rawSignScore y ^ 2 =
      y₀^2*y^2 + oddGaussianTail y ^ 2 - 2*y₀*(y*oddGaussianTail y) := by
    rw [half_raw_eq]
    unfold y₀
    ring
  simp_rw [e]
  rw [integral_sub h2 (h1.const_mul _),integral_add (standardG_memLp.integrable_sq.const_mul _)
    oddGaussianTail_lp.integrable_sq,integral_const_mul,integral_const_mul,standardG_second,
    oddGaussianTail_first,oddGaussianTail_moment,pairScoreVariance]
  have hb : capBiasUnit ^ 2 = 2/π := Real.sq_sqrt (by positivity)
  unfold y₀
  norm_num
  linear_combination (-4*halfNoise^2)*hb - (8/π)*halfNoise_square

theorem pairScoreVariance_band :
    0.06009 < pairScoreVariance ∧ pairScoreVariance < 0.060094 := by
  rw [pairScoreVariance,show 4/π = 2*(2/π) by ring]
  have hb : capBiasUnit ^ 2 = 2/π := Real.sq_sqrt (by positivity)
  have hu := biasUnit_bounds
  obtain ⟨h1,h2,_⟩ := hu
  constructor <;> linarith

end
end V8.RealModel
