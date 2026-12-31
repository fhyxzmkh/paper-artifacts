import V8Math.EdgeMass

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Edge

variable (p : Edge)

def core := {y : ℝ | |y| ≤ p.B}
def inner := p.core.indicator p.g
def mass := ∫ y, p.inner y

theorem small_tail : phi p.B / p.B ≤ 1/2097152 := by
  have hp := p.bp
  have hu : phi p.B ≤ 1/p.B^2 := by
    rw [phi_eq,neg_div,exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by positivity)]
    have hm : (√(2*π))⁻¹ ≤ 0.5 := show stdPeak ≤ 0.5 by linarith [peak_interval.2]
    linarith [Real.add_one_le_exp (p.B^2/2),mul_le_mul_of_nonneg_right hm (sq_nonneg p.B)]
  apply (div_le_div_of_nonneg_right hu hp.le).trans
  field_simp
  linarith [pow_le_pow_left₀ (by norm_num) p.big 3]

theorem gi : Integrable p.g := integrable_gaussianPDFReal _ _

theorem g_one : (∫ x, p.g x) = 1 := integral_gaussianPDFReal_eq_one _ p.νp.ne'

theorem mc : MeasurableSet p.core := measurableSet_le continuous_id.abs.measurable measurable_const

theorem mi : Measurable p.inner := p.gc.measurable.indicator p.mc

theorem ii : Integrable p.inner := p.gi.indicator p.mc

theorem inner_nn (y : ℝ) : 0 ≤ p.inner y := indicator_nonneg (fun x _ => (p.gp x).le) y

theorem outer_bound : (∫ y in p.coreᶜ, p.g y) ≤ 12*phi p.B/p.B := by
  have h := p.ray_mass (b := 1) (by norm_num) (mul_nonneg (by norm_num : (0:ℝ) ≤ 3)
    (phi_pos p.B).le) (p.gc.measurable.indicator p.mc.compl) (fun x => by
      by_cases hx : x ∈ p.coreᶜ
      · have he : p.B ≤ |x| := le_of_not_ge hx
        rw [indicator_of_mem hx,abs_of_pos (p.gp x),abs_of_nonneg (p.rp he),div_one]
        exact p.tail_g he
      · rw [indicator_of_notMem hx,abs_zero]
        exact mul_nonneg (mul_nonneg (by norm_num) (phi_pos _).le) (exp_pos _).le)
  have hh := h.2
  have hn (x : ℝ) := abs_of_nonneg (indicator_nonneg (s := p.coreᶜ)
    (f := p.g) (fun y _ => (p.gp y).le) x)
  simp_rw [hn] at hh
  rw [integral_indicator p.mc.compl] at hh
  exact hh.trans_eq (by ring)

theorem mass_bound : 1/2 ≤ p.mass ∧ p.mass ≤ 1 := by
  have he := integral_add_compl p.mc p.gi
  rw [p.g_one,← integral_indicator p.mc] at he
  change p.mass + _ = _ at he
  have h : 0 ≤ ∫ x in p.coreᶜ, p.g x := integral_nonneg (fun x => (p.gp x).le)
  have ho := p.outer_bound
  rw [mul_div_assoc] at ho
  constructor <;> linarith [p.small_tail]

theorem mass_pos : 0 < p.mass := by linarith [p.mass_bound.1]

end Edge

end
end V8.RealModel
