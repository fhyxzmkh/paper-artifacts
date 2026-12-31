import V8Math.TailBudget

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def signalDefect (t x : ℝ) := signalExcess t x - t*rawSignScore x

theorem defect_lp (t : ℝ) : MemLp (signalDefect t) 2 standardG :=
  (signalExcess_lp t).sub (rawSignScore_lp.const_mul t)

theorem defect_centered {t : ℝ} (ht : |t| ≤ 1) :
    (∫ x, signalDefect t x ∂standardG) = 0 ∧ (∫ x, x*signalDefect t x ∂standardG) = 0 := by
  constructor
  · unfold signalDefect
    rw [integral_sub ((signalExcess_lp t).integrable (by norm_num))
      ((rawSignScore_lp.integrable (by norm_num)).const_mul _),integral_const_mul,
      signalExcess_mean ht,rawSignScore_mean,mul_zero,sub_zero]
  · have he (x) : x*signalDefect t x = x*signalExcess t x - t*(x*rawSignScore x) := by
      rw [signalDefect];ring
    have h1 : Integrable (fun x => x*signalExcess t x) standardG :=
      standardG_memLp.integrable_mul (signalExcess_lp _)
    have h2 : Integrable (fun x => x*rawSignScore x) standardG :=
      standardG_memLp.integrable_mul rawSignScore_lp
    simp_rw [he]
    rw [integral_sub h1 (h2.const_mul _),integral_const_mul,
      signalExcess_first ht,rawSignScore_centered,mul_zero,sub_zero]

theorem defect_average (t : ℝ) :
    gaussianAverage halfNoise halfNoise (signalDefect t) =ᵐ[standardG] fun x =>
      gaussianAverage halfNoise halfNoise (signalExcess t) x - t*halfLead x := by
  have hp := planeMix_preserving halfNoise_rotation
  have h1 := ((signalExcess_lp t).comp_measurePreserving hp).integrable (by norm_num)
  have h2 := (rawSignScore_lp.comp_measurePreserving hp).integrable (by norm_num)
  filter_upwards [h1.prod_right_ae,h2.prod_right_ae] with x hx hy
  change Integrable (fun y => signalExcess t (halfNoise*x+halfNoise*y)) standardG at hx
  change Integrable (fun y => rawSignScore (halfNoise*x+halfNoise*y)) standardG at hy
  unfold halfLead gaussianAverage signalDefect
  rw [integral_sub hx (hy.const_mul _),integral_const_mul]

theorem signalExcess_average_neg (t x : ℝ) :
    gaussianAverage halfNoise halfNoise (signalExcess (-t)) (-x) =
      gaussianAverage halfNoise halfNoise (signalExcess t) x := by
  rw [half_excess,half_excess,neg_mul,shiftLikelihood_reflect,neg_neg,
    show -x - -(t*halfUnit) = -(x-t*halfUnit) by ring,oddGaussianTail_odd,neg_mul_neg]

theorem defect_average_neg (t : ℝ) :
    (fun x => gaussianAverage halfNoise halfNoise (signalDefect (-t)) (-x)) =ᵐ[standardG]
      gaussianAverage halfNoise halfNoise (signalDefect t) := by
  have h := standardG_neg_preserve.quasiMeasurePreserving.ae (defect_average (-t))
  filter_upwards [h,defect_average t] with x hx hy
  change gaussianAverage halfNoise halfNoise (signalDefect (-t)) (-x) =
    gaussianAverage halfNoise halfNoise (signalExcess (-t)) (-x) - -t*halfLead (-x) at hx
  rw [hx,hy,signalExcess_average_neg,halfLead_odd,neg_mul_neg]

theorem defect_energy_abs (t : ℝ) :
    (∫ x, gaussianAverage halfNoise halfNoise (signalDefect t) x ^2 ∂standardG) =
    ∫ x, gaussianAverage halfNoise halfNoise (signalDefect |t|) x ^2 ∂standardG := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
  rw [abs_of_nonpos ht]
  symm
  rw [← standardG_neg_preserve.integral_comp']
  apply integral_congr_ae
  filter_upwards [defect_average_neg t] with x hx
  exact congrArg (fun u : ℝ => u^2) hx

theorem defect_half_bound {t : ℝ} (ht : 0 < |t|) (he : |t| ≤ 0.01) :
    (∫ x, gaussianAverage halfNoise halfNoise (signalDefect t) x ^2 ∂standardG) ≤ (0.28*t^2)^2 := by
  have h := pow_le_pow_left₀ (gNorm_nonneg _) (half_linearization ht he) 2
  rw [gNorm_sq,sq_abs] at h
  rw [defect_energy_abs]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) h
  filter_upwards [defect_average |t|] with x hx
  exact congrArg (fun u : ℝ => u^2) hx

end
end V8.RealModel
