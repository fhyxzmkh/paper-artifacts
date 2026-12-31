import V8Math.PairLikelihood

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem signalC_transform (t : ℝ) (w : ℂ) :
    1+scalarTransform (signalC t 1) w =
      scalarTransform (fun x => (signalLikelihood t x:ℂ)) w := by
  have he : (fun x => 1+signalC t 1 x) = fun x => (signalLikelihood t x:ℂ) := by
    funext x
    simp [signalC,signalExcess]
  rw [← scalarTransform_add_one (signalC_lp t 1),he]

theorem pair_transform_norm (t : ℝ) (z : ℂ) :
    ‖scalarTransform (fun x => (pairMarginal (signalLikelihood t) x:ℂ)) z‖^2 =
      ‖1+scalarTransform (signalC t 1) (z/(√(2:ℝ):ℂ))‖^((2:ℝ)*2) := by
  rw [pairMarginal_transform (signalLikelihood_lp t),signalC_transform,norm_pow,
    ← pow_mul,← Real.rpow_natCast]
  norm_num

theorem capPhi_pair_likelihood (t : ℝ) :
    capPhi (signalC t 1) 2 = ∫ y, pairMarginal (signalLikelihood t) y ^ 2 ∂standardG := by
  rw [← scalarTransform_real_norm (pairMarginal_lp (signalLikelihood_lp t)),capPhi]
  simp_rw [pair_transform_norm]

theorem capPhi_pair (t : ℝ) :
    capPhi (signalC t 1) 2 = Real.exp (pairOffset t ^ 2) *
      ∫ x, pairWeight t (x+pairOffset t)^2 ∂standardG := by
  rw [capPhi_pair_likelihood,pair_likelihood,← gNorm_sq,tiltTranslate_norm _ (pairWeight_meas _),
    mul_pow,gNorm_sq,sq (Real.exp _),← Real.exp_add,add_halves]

end
end V8.RealModel
