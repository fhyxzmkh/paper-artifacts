import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
open Real MeasureTheory
namespace Polar
noncomputable section
/- Appendix F. The transformed integral, including differentiability,
integrability, and both endpoints. No probabilistic limit is taken here. -/
def kernel (y : ℝ) := (1+y^2)*(1-3*y^2+y^4/4)/(1+y^2/2)^4
def anti (y : ℝ) := (-12*y^5+4*y^3+24*y)/(3*(y^2+2)^3)

theorem kernel_deriv (x : ℝ) : HasDerivAt anti (kernel x) x := by
  have g := hasDerivAt_id' x
  have hn := (((g.pow 5).const_mul (-12 : ℝ)).add ((g.pow 3).const_mul (4 : ℝ))).add
    (g.const_mul (24 : ℝ))
  have hd := (((g.pow 2).add_const (2 : ℝ)).pow 3).const_mul (3 : ℝ)
  have hg := hn.div hd (by dsimp; positivity)
  unfold anti kernel
  convert hg using 1
  simp only [Pi.pow_apply, Pi.add_apply]
  have h : 0 < x^2+2 := by positivity
  rw [show 1+x^2/2=(x^2+2)/2 by ring]
  field_simp
  ring

theorem leading_integral : (∫ y in (0:ℝ)..1, kernel y) = 16/81 := by
  have hc : Continuous kernel := by
    unfold kernel
    fun_prop (disch := intros; positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => kernel_deriv x) (hc.intervalIntegrable 0 1)]
  norm_num [anti]

theorem leading_coefficient :
    (3/8:ℝ) * (∫ y in (0:ℝ)..1, kernel y) = 2/27 := by
  rw [leading_integral]
  norm_num

/-- Final band estimate given the cutoff expectation bound, not the
trigonometric certificate that produces this input. -/
theorem separation_constants {r E : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/10)
    (he : E ≤ 65/100) :
    2/27 + (E-4/9)/4 + 3*π*r*(1+r/(0.97)^2)/(64*(0.97)^3) < (0.144:ℝ)
    ∧ (0.147:ℝ) < 3*π/64 := by
  have hv : π*r ≤ 3.1416*(1/10) :=
    mul_le_mul pi_lt_d4.le hr' hr (by norm_num)
  have hw : π*r*(1+r/(0.97)^2) ≤ 3.1416*(1/10)*(1+(1/10)/(0.97)^2) :=
    mul_le_mul hv (by exact add_le_add_right (div_le_div_of_nonneg_right hr' (by norm_num)) _) (by positivity) (by norm_num)
  constructor
  · rw [show 3*π*r*(1+r/(0.97)^2) = 3*(π*r*(1+r/(0.97)^2)) by ring]
    have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw
      (by norm_num : (0:ℝ) ≤ 3)) (by norm_num : (0:ℝ) ≤ 64*0.97^3)
    exact lt_of_le_of_lt (add_le_add (add_le_add_right
      (div_le_div_of_nonneg_right (sub_le_sub_right he _) (by norm_num : (0:ℝ) ≤ 4)) _) hm)
      (by norm_num)
  · linarith only [pi_gt_d4]

theorem feedback_constant :
    8/(3*π) < 2/√5 := by
  have ht := pi_gt_d2
  have hh : √(5:ℝ) < 2.24 := by nlinarith [sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem imbalance_step {b gain v : ℝ} (hb : 0 ≤ b) (hv : (2:ℝ)/5 ≤ v)
    (taylor : gain ≥ v^2*b/20 - 3*b/800) : b/250 ≤ gain := by
  have hv' : 4/25 ≤ v^2 := by nlinarith
  linarith only [taylor, hb, mul_le_mul_of_nonneg_right hv' hb]

theorem two_batch_strict {u b : ℝ} (hu : 0 < u) (hb : 0 < b) :
    1 - √u - b * √u * (2 / ((8 / (3 * π)) * √5) - 1) < 1 - √u := by
  have h := feedback_constant
  rw [lt_div_iff₀ (by positivity)] at h
  have hl : 1 < 2 / ((8 / (3 * π)) * √5) := by
    rw [lt_div_iff₀ (by positivity), one_mul]
    exact h
  exact sub_lt_self _ (mul_pos (by positivity) (sub_pos.mpr hl))

theorem sixth_moment_budget {p M₀ M₂ M₄ M₆ c₃ : ℝ}
    (hp : 0 < p) (h₀ : M₀ = 2*p) (h₂ : M₂ ≤ 2*M₀)
    (h₄ : M₄ ≤ 6*M₂) (h₆ : M₆ ≤ 10*M₄)
    (triangle : c₃*p ≤ 4*(M₆/2+8*p)) : c₃ ≤ 512 := by
  apply le_of_mul_le_mul_right _ hp
  linarith

theorem rectangle_moment_bound {u b h : ℝ} (hu : 0 < u) (hb : 0 < b) (hh : 0 < h)
    (size : b ≤ h*u/4) :
    2/√5 ≤ 1 / √(1 + b / (h*u)) := by
  have hp : 0 < h*u := by positivity
  have hρ : b/(h*u) ≤ 1/4 := by rw [div_le_iff₀ hp]; linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hh' := sq_sqrt (show 0 ≤ 1 + b/(h*u) by positivity)
  have he := sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  nlinarith [sqrt_nonneg 5]

end
end Polar

#print axioms Polar.kernel_deriv
#print axioms Polar.leading_integral
#print axioms Polar.leading_coefficient
#print axioms Polar.separation_constants
#print axioms Polar.feedback_constant
#print axioms Polar.imbalance_step
#print axioms Polar.two_batch_strict
#print axioms Polar.sixth_moment_budget
#print axioms Polar.rectangle_moment_bound
