import V8Math.SignalLead

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def halfUnit : ℝ := capBiasUnit*halfNoise

theorem halfUnit_pos : 0 < halfUnit := mul_pos biasUnit_pos halfNoise_pos

theorem halfUnit_sq : halfUnit ^ 2 = 1/π := by
  rw [halfUnit,mul_pow,halfNoise_square,show capBiasUnit^2 = 2/π from Real.sq_sqrt (by positivity)]
  ring

theorem halfUnit_eq : halfUnit = 1/√π := by
  have h := halfUnit_sq
  rw [← Real.sqrt_sq halfUnit_pos.le,h,Real.sqrt_div zero_le_one,Real.sqrt_one]

theorem half_scale (t : ℝ) : 2*halfNoise*(t*halfUnit) = t*capBiasUnit := by
  unfold halfUnit
  linear_combination 2*t*capBiasUnit*halfNoise_square

theorem shiftLikelihood_split (t x y : ℝ) :
    shiftLikelihood (t*capBiasUnit) (halfNoise*x+halfNoise*y) =
      shiftLikelihood (t*halfUnit) x * shiftLikelihood (t*halfUnit) y := by
  unfold shiftLikelihood halfUnit
  rw [← Real.exp_add]
  congr 1
  linear_combination (t*capBiasUnit)^2*halfNoise_square

theorem signWeight_half_integral (t x : ℝ) :
    (∫ y, signWeight t (halfNoise*x+halfNoise*y) ∂standardG) = 1-t*oddGaussianTail x := by
  unfold signWeight
  rw [integral_sub (integrable_const _) ((shifted_sign_integrable _ _).const_mul _),
    integral_const_mul,shifted_sign_expectation _ halfNoise_pos,
    mul_div_cancel_left₀ _ halfNoise_pos.ne',integral_const,probReal_univ,one_smul]

theorem half_likelihood (t x : ℝ) :
    gaussianAverage halfNoise halfNoise (signalLikelihood t) x =
      shiftLikelihood (t*halfUnit) x * (1-t*oddGaussianTail (x-t*halfUnit)) := by
  let g := fun y : ℝ => signWeight t (halfNoise*x+halfNoise*y-t*capBiasUnit)
  have mg : Measurable g := (signWeight_meas _).comp (by fun_prop :
    Measurable (fun y : ℝ => halfNoise*x+halfNoise*y-t*capBiasUnit))
  have e (y : ℝ) : g (y+t*halfUnit) =
      signWeight t (halfNoise*(x-t*halfUnit)+halfNoise*y) := by
    unfold g
    congr 1
    linarith only [half_scale t]
  have ec (y : ℝ) : signalLikelihood t (halfNoise*x+halfNoise*y) =
      shiftLikelihood (t*halfUnit) x * (shiftLikelihood (t*halfUnit) y * g y) := by
    rw [signalLikelihood,shiftLikelihood_split,mul_assoc]
  unfold gaussianAverage
  simp_rw [ec]
  rw [integral_const_mul,shiftLikelihood_integral _ mg]
  simp_rw [e]
  rw [signWeight_half_integral]

theorem half_excess (t x : ℝ) :
    gaussianAverage halfNoise halfNoise (signalExcess t) x =
      shiftLikelihood (t*halfUnit) x * (1-t*oddGaussianTail (x-t*halfUnit)) - 1 := by
  have hi : Integrable (fun y => signalLikelihood t (halfNoise*x+halfNoise*y)) standardG := by
    have mg := (signalLikelihood_meas t).comp
      (by fun_prop : Measurable (fun y : ℝ => halfNoise*x+halfNoise*y))
    have ha := ((shiftLikelihood_lp (t*halfUnit)).integrable (by norm_num)).mul_const (1+|t|)
    apply (ha.const_mul (shiftLikelihood (t*halfUnit) x)).mono' mg.aestronglyMeasurable
    apply ae_of_all
    intro y
    obtain ⟨hl,hu⟩ := signWeight_bound (le_refl |t|) (halfNoise*x+halfNoise*y-t*capBiasUnit)
    dsimp only [Function.comp_apply]
    rw [Real.norm_eq_abs,signalLikelihood,shiftLikelihood_split,abs_mul,abs_of_pos
      (show 0 < shiftLikelihood (t*halfUnit) x * shiftLikelihood (t*halfUnit) y from
        mul_pos (Real.exp_pos _) (Real.exp_pos _)),← mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,hu⟩)
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  rw [← half_likelihood]
  unfold gaussianAverage signalExcess
  rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul]

theorem half_norm_sq (t : ℝ) :
    signalNorm t (1/2)^2 =
      ∫ x, gaussianAverage halfNoise halfNoise (signalExcess t) x ^ 2 ∂standardG := by
  rw [signalNorm,Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)),show (1:ℝ)-1/2=1/2 by norm_num]
  rfl

end
end V8.RealModel
