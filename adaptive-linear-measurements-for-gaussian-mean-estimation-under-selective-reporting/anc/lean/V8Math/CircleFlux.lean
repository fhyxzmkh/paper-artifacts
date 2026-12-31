import V8Math.FluxContinuous

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 250000
namespace V8.RealModel
noncomputable section

variable {F : ℂ → ℂ} {q : ℝ}

def circlePower (F : ℂ → ℂ) (q r : ℝ) :=
  angleIntegral fun θ => radialSquare F r θ ^ q
def circleSlope (F : ℂ → ℂ) (q r : ℝ) :=
  angleIntegral fun θ => 2 * radialPart F r θ * q * radialSquare F r θ ^ (q-1)
def circleEnergy (F : ℂ → ℂ) (q r : ℝ) :=
  angleIntegral fun θ => diskDensity F q (planePoint r θ)
def circleFlux (F : ℂ → ℂ) (q r : ℝ) := angleIntegral (radiusFlux F q r)

theorem circleSlope_cont (h : Differentiable ℂ F) (hq : 2 ≤ q) :
    Continuous (circleSlope F q) := by
  apply angleIntegral_cont (f := fun r θ => 2*radialPart F r θ*q*radialSquare F r θ^(q-1))
  exact ((continuous_const.mul (radialPart_cont h)).mul continuous_const).mul
    ((radialSquare_cont h).rpow_const (fun _ => Or.inr (by linarith)))

theorem circleEnergy_cont (h : Differentiable ℂ F) (hq : 2 ≤ q) :
    Continuous (circleEnergy F q) :=
  angleIntegral_cont (f := fun r θ => diskDensity F q (planePoint r θ))
    ((diskDensity_cont h hq).comp planePoint_cont)

theorem circlePower_deriv (h : Differentiable ℂ F) (hq : 2 ≤ q) (r : ℝ) :
    HasDerivAt (circlePower F q) (circleSlope F q r) r := by
  apply angleIntegral_deriv (f := fun r θ => radialSquare F r θ ^ q)
    (g := fun r θ => 2*radialPart F r θ*q*radialSquare F r θ^(q-1))
  · exact (radialSquare_cont h).rpow_const (fun _ => Or.inr (by linarith))
  · exact ((continuous_const.mul (radialPart_cont h)).mul continuous_const).mul
      ((radialSquare_cont h).rpow_const (fun _ => Or.inr (by linarith)))
  · exact fun r θ => (radialSquare_radius h r θ).rpow_const (Or.inr (by linarith))

theorem circlePower_zero (h0 : F 0 = 1) (q : ℝ) : circlePower F q 0 = 2*π := by
  simp [circlePower,angleIntegral,radialSquare,radialValue,planePoint,h0]
  ring

theorem circleFlux_zero (F : ℂ → ℂ) (q : ℝ) : circleFlux F q 0 = 0 := by
  simp [circleFlux,angleIntegral,radiusFlux]

theorem angle_integral_balance {a : ℝ} {f d g : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (hd : Continuous (Function.uncurry d))
    (hg : Continuous (Function.uncurry g))
    (hfg : ∀ r θ, HasDerivAt (fun x => f x θ) (a*r*d r θ - g r θ) r)
    (h0 : ∀ r, angleIntegral (g r) = 0) (r : ℝ) :
    HasDerivAt (fun x => angleIntegral (f x)) (a*r*angleIntegral (d r)) r := by
  let y := fun x θ => a*x*d x θ - g x θ
  have hy : Continuous (Function.uncurry y) :=
    ((continuous_const.mul continuous_fst).mul hd).sub hg
  have h := angleIntegral_deriv hf hy hfg r
  have h1 : Continuous (fun θ => a*r*d r θ) := continuous_const.mul (radial_section_cont hd r)
  have h2 := radial_section_cont hg r
  have e : angleIntegral (y r) = a*r * angleIntegral (d r) := by
    unfold angleIntegral y
    rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
    rw [show (∫ θ in (-π)..π, g r θ) = 0 from h0 r,sub_zero]
  rw [e] at h
  exact h

theorem circleFlux_deriv (h : Differentiable ℂ F) (hq : 2 ≤ q) (r : ℝ) :
    HasDerivAt (circleFlux F q) (2*q*r * circleEnergy F q r) r := by
  exact angle_integral_balance (a := 2*q) (f := radiusFlux F q)
    (d := fun x θ => diskDensity F q (planePoint x θ)) (g := angleFluxPrime F q)
    (radiusFlux_cont h hq) ((diskDensity_cont h hq).comp planePoint_cont)
    (angleFluxPrime_cont h hq) (radiusFlux_derivative h hq) (angleFluxPrime_zero h hq) r

end
end V8.RealModel
