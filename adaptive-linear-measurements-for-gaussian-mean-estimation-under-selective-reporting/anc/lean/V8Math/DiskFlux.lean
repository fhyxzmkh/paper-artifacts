import V8Math.RadialFrame

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open Complex
variable {F : ℂ → ℂ}

def radialSquare (F : ℂ → ℂ) (r θ : ℝ) := ‖radialValue F r θ‖^2

def radialCurvature (F : ℂ → ℂ) (r θ : ℝ) :=
  inner ℝ (radialValue F r θ) (radialSecond F r θ)

theorem radialSquare_radius (h : Differentiable ℂ F) (r θ : ℝ) :
    HasDerivAt (fun x => radialSquare F x θ) (2*radialPart F r θ) r :=
  (value_radius h r θ).norm_sq

theorem radialSquare_angle (h : Differentiable ℂ F) (r θ : ℝ) :
    HasDerivAt (radialSquare F r) (2*(r*angularPart F r θ)) θ := by
  have hd := (value_angle h r θ).norm_sq
  rw [real_inner_smul_right] at hd
  exact hd

theorem radialPart_radius (h : Differentiable ℂ F) (r θ : ℝ) :
    HasDerivAt (fun x => radialPart F x θ)
      (radialCurvature F r θ + ‖radialSlope F r θ‖^2) r := by
  have hd := HasDerivAt.inner ℝ (value_radius h r θ) (slope_radius h r θ)
  rw [real_inner_self_eq_norm_sq] at hd
  exact hd

theorem angularPart_angle (h : Differentiable ℂ F) (r θ : ℝ) :
    HasDerivAt (angularPart F r)
      ((-(r*radialCurvature F r θ) - radialPart F r θ) + r*‖radialSlope F r θ‖^2) θ := by
  have hd := HasDerivAt.inner ℝ (value_angle h r θ) (angle_tangent h r θ)
  rw [inner_sub_right,inner_neg_right,real_inner_smul_right,real_inner_smul_left,
    real_inner_self_eq_norm_sq,norm_mul,Complex.norm_I,one_mul] at hd
  exact hd

def radiusFlux (F : ℂ → ℂ) (q r θ : ℝ) :=
  r * (radialSquare F r θ ^ (q-1) * radialPart F r θ)
def angleFlux (F : ℂ → ℂ) (q r θ : ℝ) :=
  radialSquare F r θ ^ (q-1) * angularPart F r θ
def diskDensity (F : ℂ → ℂ) (q : ℝ) (z : ℂ) :=
  ‖deriv F z‖^2 * (‖F z‖^2)^(q-1)
def angleFluxPrime (F : ℂ → ℂ) (q r θ : ℝ) :=
  (2*(r*angularPart F r θ)*(q-1)*radialSquare F r θ^(q-1-1))*angularPart F r θ +
    radialSquare F r θ^(q-1)*
      ((-(r*radialCurvature F r θ)-radialPart F r θ)+r*‖radialSlope F r θ‖^2)

theorem angleFlux_derivative (h : Differentiable ℂ F) {q : ℝ} (hq : 2 ≤ q) (r θ : ℝ) :
    HasDerivAt (angleFlux F q r) (angleFluxPrime F q r θ) θ :=
  ((radialSquare_angle h r θ).rpow_const (Or.inr (by linarith : 1 ≤ q-1))).mul
    (angularPart_angle h r θ)

theorem radial_square_mul {q x : ℝ} (hq : 2 ≤ q) (hx : 0 ≤ x) :
    x^(q-1-1)*x = x^(q-1) := by
  rw [← Real.rpow_add_one' hx (by linarith : q-1-1+1 ≠ 0),sub_add_cancel]

theorem radiusFlux_derivative (h : Differentiable ℂ F) {q : ℝ} (hq : 2 ≤ q) (r θ : ℝ) :
    HasDerivAt (fun t => radiusFlux F q t θ)
      (2*q*r*diskDensity F q (planePoint r θ) - angleFluxPrime F q r θ) r := by
  have hd := (hasDerivAt_id' r).mul
    (((radialSquare_radius h r θ).rpow_const (Or.inr (by linarith : 1 ≤ q-1))).mul
      (radialPart_radius h r θ))
  have e : diskDensity F q (planePoint r θ) =
      ‖radialSlope F r θ‖^2 * radialSquare F r θ^(q-1) := by
    rw [diskDensity,radialSlope,norm_mul,phaseVector_norm,mul_one]
    rfl
  have hb : radialPart F r θ ^2 + angularPart F r θ ^2 =
      radialSquare F r θ * ‖radialSlope F r θ‖^2 := plane_inner_split _ _
  have hc := radial_square_mul hq (show 0 ≤ radialSquare F r θ from sq_nonneg _)
  rw [e,angleFluxPrime]
  have hd' : HasDerivAt (fun t => radiusFlux F q t θ)
      (1*(radialSquare F r θ^(q-1)*radialPart F r θ) +
       r*((2*radialPart F r θ*(q-1)*radialSquare F r θ^(q-1-1))*radialPart F r θ +
         radialSquare F r θ^(q-1)*(radialCurvature F r θ + ‖radialSlope F r θ‖^2))) r := hd
  convert hd' using 1
  linear_combination -2*r*(q-1)*radialSquare F r θ^(q-1-1)*hb -
    2*r*(q-1)*‖radialSlope F r θ‖^2*hc

end
end V8.RealModel
