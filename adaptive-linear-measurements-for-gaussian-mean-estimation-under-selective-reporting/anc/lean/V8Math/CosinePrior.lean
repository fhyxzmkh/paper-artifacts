import V8Math.Band

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def priorRoot (t : ℝ) := cos (π*t/2)
def priorFlux (t : ℝ) := -π*sin (π*t/2)
def priorDensity (t : ℝ) := priorRoot t^2

theorem priorRoot_cont : Continuous priorRoot := by unfold priorRoot;fun_prop

theorem priorFlux_cont : Continuous priorFlux := by unfold priorFlux;fun_prop

theorem priorDensity_cont : Continuous priorDensity := priorRoot_cont.pow 2

theorem prior_boundary : priorDensity (-1) = 0 ∧ priorDensity 1 = 0 := by
  simp [priorDensity,priorRoot,neg_div]

theorem prior_deriv (t : ℝ) : HasDerivAt priorDensity (priorRoot t*priorFlux t) t := by
  have hh := (((hasDerivAt_id' t).const_mul π).div_const 2).cos.pow 2
  convert hh using 1
  · rfl
  unfold priorRoot priorFlux
  ring

theorem prior_identity (t : ℝ) : priorDensity t = (1+cos (π*t))/2 := by
  unfold priorDensity priorRoot
  rw [show cos (π*t) = 2*cos (π*t/2)^2-1 by
    rw [← cos_two_mul,show 2*(π*t/2) = π*t by ring]]
  ring

theorem prior_total : (∫ t in (-1:ℝ)..1, priorDensity t) = 1 := by
  have hd (t : ℝ) : HasDerivAt (fun s => (s + sin (π*s)/π)/2) (priorDensity t) t := by
    rw [prior_identity]
    convert ((hasDerivAt_id' t).add (((hasDerivAt_id' t).const_mul π).sin.div_const π)).div_const 2
      using 1
    have hp := pi_pos
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (priorDensity_cont.intervalIntegrable _ _)]
  simp
  ring

theorem prior_flux_sq (t : ℝ) : priorFlux t^2 = π^2*(1-priorDensity t) := by
  rw [priorFlux,priorDensity,priorRoot,mul_pow,neg_sq]
  rw [show 1-cos (π*t/2)^2 = sin (π*t/2)^2 by linarith [sin_sq_add_cos_sq (π*t/2)]]

theorem prior_information : (∫ t in (-1:ℝ)..1, priorFlux t^2) = π^2 := by
  simp_rw [prior_flux_sq]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    intervalIntegrable_const (priorDensity_cont.intervalIntegrable _ _),
    prior_total,intervalIntegral.integral_const,smul_eq_mul]
  ring

end
end V8.RealModel
