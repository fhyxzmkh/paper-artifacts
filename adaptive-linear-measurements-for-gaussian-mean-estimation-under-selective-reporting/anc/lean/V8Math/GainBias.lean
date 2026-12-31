import V8Math.GainAbsolute
import V8Math.BandShape

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def gainDerivative (f h : ℝ → ℝ) := ∫ x, f x*h x ∂standardG

variable {f h : ℝ → ℝ} {I D q : ℝ}

theorem GainProfile.dual (p : GainProfile f I D) (hh : BandShape h) (q : ℝ) :
    |shapeBias h+q*gainDerivative f h| ≤ (∫ x, |gainAdjusted q f x| ∂standardG)/capBiasUnit := by
  have hx : Integrable (fun x => x*h x) standardG :=
    hh.uniform.mul_integrable hh.meas std_fourLp.integrable
  have hf : Integrable (fun x => f x*h x) standardG :=
    hh.uniform.mul_integrable hh.meas (p.lp.integrable (by norm_num))
  have hi := (p.adjusted q).integrable (by norm_num)
  have hj : Integrable (fun x => gainAdjusted q f x*h x) standardG :=
    hh.uniform.mul_integrable hh.meas hi
  have he (x) : gainAdjusted q f x*h x = x*h x+capBiasUnit*q*(f x*h x) :=
    by unfold gainAdjusted;ring
  have ht : shapeBias h+q*gainDerivative f h =
      (∫ x, gainAdjusted q f x*h x ∂standardG)/capBiasUnit := by
    simp_rw [he]
    rw [integral_add hx (hf.const_mul _),integral_const_mul,shapeBias,gainDerivative]
    have := biasUnit_pos
    field_simp
  rw [ht,abs_div,abs_of_pos biasUnit_pos]
  apply div_le_div_of_nonneg_right _ biasUnit_pos.le
  refine (abs_integral_le_integral_abs).trans (integral_mono hj.abs hi.abs fun x => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hh.bound x)

theorem GainProfile.bias (p : GainProfile f I D) (hh : BandShape h) (hq : 0 ≤ q) :
    |shapeBias h+q*gainDerivative f h| ≤ gainBiasBound q I D :=
  (p.dual hh q).trans (p.absolute hq)

theorem gain_mixed_derivative (hh : BandShape h) (a : ℝ) :
    gainDerivative (gainMixed a) h = gainDerivative gainF h+a*gainDerivative rawSignScore h := by
  have hf : Integrable (fun x => gainF x*h x) standardG :=
    hh.uniform.mul_integrable hh.meas (gainF_lp.integrable (by norm_num))
  have hg : Integrable (fun x => rawSignScore x*h x) standardG :=
    hh.uniform.mul_integrable hh.meas raw_score_fourLp.integrable
  have he (x) : gainMixed a x*h x = gainF x*h x+a*(rawSignScore x*h x) := by unfold gainMixed;ring
  unfold gainDerivative
  simp_rw [he]
  rw [integral_add hf (hg.const_mul _),integral_const_mul]

theorem gain_bias (hh : BandShape h) {a : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) :
    |shapeBias h+q*(gainDerivative gainF h+a*gainDerivative rawSignScore h)| ≤
      gainBiasBound q (gainInfo+a*signVariance) (3-capBiasUnit+a) := by
  rw [← gain_mixed_derivative hh]
  exact (mixed_profile ha).bias hh hq

end
end V8.RealModel
