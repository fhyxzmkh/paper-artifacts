import V8Math.TransformAnalytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open Complex

def phaseVector (θ : ℝ) : ℂ := Complex.exp (θ*Complex.I)
def planePoint (r θ : ℝ) := (r:ℂ)*phaseVector θ
def radialValue (F : ℂ → ℂ) (r θ : ℝ) := F (planePoint r θ)
def radialSlope (F : ℂ → ℂ) (r θ : ℝ) := deriv F (planePoint r θ)*phaseVector θ
def radialSecond (F : ℂ → ℂ) (r θ : ℝ) :=
  deriv (deriv F) (planePoint r θ)*phaseVector θ^2

def radialPart (F : ℂ → ℂ) (r θ : ℝ) :=
  inner ℝ (radialValue F r θ) (radialSlope F r θ)

def angularPart (F : ℂ → ℂ) (r θ : ℝ) :=
  inner ℝ (radialValue F r θ) (I*radialSlope F r θ)

theorem plane_inner_split (z v : ℂ) :
    inner ℝ z v ^ 2 + inner ℝ z (I*v) ^ 2 = ‖z‖^2 * ‖v‖^2 := by
  have he (x y : ℂ) : inner ℝ x y = x.re*y.re+x.im*y.im := by
    change (y * star x).re = _
    simp
    ring
  rw [he,he,Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  simp
  ring

theorem phaseVector_norm (θ : ℝ) : ‖phaseVector θ‖ = 1 := by
  simp [phaseVector,Complex.norm_exp]

theorem phaseVector_deriv (θ : ℝ) :
    HasDerivAt phaseVector (I*phaseVector θ) θ := by
  have h := ((hasDerivAt_id' θ).ofReal_comp.mul_const I).cexp
  simp only [Complex.ofReal_one,one_mul] at h
  rw [mul_comm I]
  exact h

theorem point_radius (r θ : ℝ) :
    HasDerivAt (fun x => planePoint x θ) (phaseVector θ) r := by
  simpa only [planePoint,Complex.ofReal_one,one_mul] using
    (hasDerivAt_id' r).ofReal_comp.mul_const (phaseVector θ)

theorem point_angle (r θ : ℝ) :
    HasDerivAt (planePoint r) (r • (I*phaseVector θ)) θ :=
  (phaseVector_deriv θ).const_mul (r:ℂ)

variable {F : ℂ → ℂ}

theorem value_radius (h : Differentiable ℂ F) (r θ : ℝ) :
    HasDerivAt (fun x => radialValue F x θ) (radialSlope F r θ) r :=
  (h _).hasDerivAt.comp r (point_radius r θ)

theorem slope_radius (h : Differentiable ℂ F) (r θ : ℝ) :
    HasDerivAt (fun x => radialSlope F x θ) (radialSecond F r θ) r := by
  have hh := ((h.deriv _).hasDerivAt.comp r (point_radius r θ)).mul_const (phaseVector θ)
  simpa only [radialSlope,radialSecond,Function.comp_def,mul_assoc,sq] using hh

theorem value_angle (h : Differentiable ℂ F) (r θ : ℝ) :
    HasDerivAt (radialValue F r) (r • (I*radialSlope F r θ)) θ := by
  have hh := (h _).hasDerivAt.comp θ (point_angle r θ)
  have e : deriv F (planePoint r θ)*(r • (I*phaseVector θ)) =
      r • (I*radialSlope F r θ) := by
    simp only [radialSlope,Complex.real_smul]
    ring
  rw [← e]
  exact hh

theorem angle_tangent (h : Differentiable ℂ F) (r θ : ℝ) :
    HasDerivAt (fun x => I*radialSlope F r x)
      (-(r • radialSecond F r θ) - radialSlope F r θ) θ := by
  have hd := (((h.deriv _).hasDerivAt.comp θ (point_angle r θ)).mul
    (phaseVector_deriv θ)).const_mul I
  have e : I*(deriv (deriv F) (planePoint r θ)*(r • (I*phaseVector θ))*phaseVector θ +
      deriv F (planePoint r θ)*(I*phaseVector θ)) =
      -(r • radialSecond F r θ) - radialSlope F r θ := by
    simp only [radialSecond,radialSlope,Complex.real_smul]
    linear_combination ((r:ℂ)*deriv (deriv F) (planePoint r θ)*phaseVector θ^2 +
      deriv F (planePoint r θ)*phaseVector θ)*Complex.I_sq
  rw [← e]
  exact hd

end
end V8.RealModel
