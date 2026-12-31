import V8Math.AngleIntegral

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open Complex

theorem phaseVector_cont : Continuous phaseVector := by unfold phaseVector; fun_prop

theorem planePoint_cont : Continuous (Function.uncurry planePoint) :=
  (Complex.continuous_ofReal.comp continuous_fst).mul (phaseVector_cont.comp continuous_snd)

variable {F : ℂ → ℂ} {q : ℝ}

theorem radialValue_cont (h : Differentiable ℂ F) :
    Continuous (Function.uncurry (radialValue F)) := h.continuous.comp planePoint_cont

theorem radialSlope_cont (h : Differentiable ℂ F) :
    Continuous (Function.uncurry (radialSlope F)) :=
  (h.deriv.continuous.comp planePoint_cont).mul (phaseVector_cont.comp continuous_snd)

theorem radialSecond_cont (h : Differentiable ℂ F) :
    Continuous (Function.uncurry (radialSecond F)) :=
  (h.deriv.deriv.continuous.comp planePoint_cont).mul ((phaseVector_cont.comp continuous_snd).pow 2)

theorem radialSquare_cont (h : Differentiable ℂ F) :
    Continuous (Function.uncurry (radialSquare F)) := (radialValue_cont h).norm.pow 2

theorem radialPart_cont (h : Differentiable ℂ F) :
    Continuous (Function.uncurry (radialPart F)) :=
  (radialValue_cont h).inner (radialSlope_cont h)

theorem angularPart_cont (h : Differentiable ℂ F) :
    Continuous (Function.uncurry (angularPart F)) :=
  (radialValue_cont h).inner (continuous_const.mul (radialSlope_cont h))

theorem radialCurvature_cont (h : Differentiable ℂ F) :
    Continuous (Function.uncurry (radialCurvature F)) :=
  (radialValue_cont h).inner (radialSecond_cont h)

theorem radiusFlux_cont (h : Differentiable ℂ F) (hq : 2 ≤ q) :
    Continuous (Function.uncurry (radiusFlux F q)) :=
  continuous_fst.mul (((radialSquare_cont h).rpow_const
    (fun _ => Or.inr (by linarith : 0 ≤ q-1))).mul (radialPart_cont h))

theorem diskDensity_cont (h : Differentiable ℂ F) (hq : 2 ≤ q) :
    Continuous (diskDensity F q) :=
  (h.deriv.continuous.norm.pow 2).mul
    ((h.continuous.norm.pow 2).rpow_const (fun _ => Or.inr (by linarith : 0 ≤ q-1)))

theorem angleFluxPrime_cont (h : Differentiable ℂ F) (hq : 2 ≤ q) :
    Continuous (Function.uncurry (angleFluxPrime F q)) := by
  have h1 := (radialSquare_cont h).rpow_const (fun _ => Or.inr (by linarith : 0 ≤ q-1))
  have h2 := (radialSquare_cont h).rpow_const (fun _ => Or.inr (by linarith : 0 ≤ q-1-1))
  have ha := angularPart_cont h
  have hc := radialCurvature_cont h
  have hr := radialPart_cont h
  have hs := (radialSlope_cont h).norm.pow 2
  exact ((((continuous_const.mul (continuous_fst.mul ha)).mul continuous_const).mul h2).mul ha).add
    (h1.mul (((continuous_fst.mul hc).neg.sub hr).add (continuous_fst.mul hs)))

theorem radial_section_cont {g : ℝ → ℝ → ℝ} (hg : Continuous (Function.uncurry g)) (r : ℝ) :
    Continuous (g r) := hg.comp (continuous_const.prodMk continuous_id)

theorem angleFluxPrime_zero (h : Differentiable ℂ F) (hq : 2 ≤ q) (r : ℝ) :
    angleIntegral (angleFluxPrime F q r) = 0 := by
  have hh : Continuous (angleFluxPrime F q r) :=
    radial_section_cont (angleFluxPrime_cont h hq) r
  apply integral_angle_periodic hh (angleFlux_derivative h hq r)
  have he : phaseVector π = phaseVector (-π) := by
    simp only [phaseVector,Complex.ofReal_neg,neg_mul,Complex.exp_neg,Complex.exp_pi_mul_I]
    norm_num
  simp only [angleFlux,angularPart,radialSquare,radialValue,radialSlope,planePoint,he]

end
end V8.RealModel
