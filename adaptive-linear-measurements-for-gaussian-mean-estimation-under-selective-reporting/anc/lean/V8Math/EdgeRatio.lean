import V8Math.EdgeVariance

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Edge

variable (p : Edge)

def g := gaussianPDFReal 0 p.ν
def base := gaussianPDFReal p.h 1
def ell (y : ℝ) := -log p.v/2+p.h^2/2-p.h*y-p.d*y^2/(2*p.v)
def quad (s : ℝ) := -s-p.ξ*s^2/2

theorem gp (y : ℝ) : 0 < p.g y := gaussianPDFReal_pos _ _ y p.νp.ne'

theorem basep (y : ℝ) : 0 < p.base y := gaussianPDFReal_pos _ _ y one_ne_zero

theorem gc : Continuous p.g := by
  unfold g
  simp only [gaussianPDFReal_def]
  fun_prop

theorem basec : Continuous p.base := by
  unfold base
  simp only [gaussianPDFReal_def]
  fun_prop

theorem g_formula (y : ℝ) : p.g y = stdPeak * (√p.v)⁻¹ * exp (-y^2/(2*p.v)) := by
  simp only [g,gaussianPDFReal_def,sub_zero,show (p.ν:ℝ) = p.v from rfl,
    sqrt_mul (by positivity : 0 ≤ 2*π),mul_inv,stdPeak]

theorem base_formula (y : ℝ) : p.base y = stdPeak * exp (-(y-p.h)^2/2) := by
  simp only [base,gaussianPDFReal_def,NNReal.coe_one,mul_one,stdPeak]

theorem log_g (y : ℝ) : log (p.g y) = log stdPeak-log p.v/2-y^2/(2*p.v) := by
  have hs := sqrt_pos.mpr p.vp
  have hc : 0 < stdPeak := by linarith [peak_interval.1]
  rw [p.g_formula,log_mul (by positivity) (exp_pos _).ne',log_exp,
    log_mul hc.ne' (inv_pos.mpr hs).ne',log_inv,log_sqrt p.vp.le]
  ring

theorem log_base (y : ℝ) : log (p.base y) = log stdPeak-(y-p.h)^2/2 := by
  have hc : 0 < stdPeak := by linarith [peak_interval.1]
  rw [p.base_formula,log_mul hc.ne' (exp_pos _).ne',log_exp]
  ring

theorem ratio (y : ℝ) : log (p.g y)-log (p.base y) = p.ell y := by
  rw [p.log_g,p.log_base,ell]
  have hv := p.vp
  have he : p.d = 1-p.v := by rw [v];ring
  rw [he]
  field_simp
  ring

theorem ratio_exp (y : ℝ) : p.base y * exp (p.ell y) = p.g y := by
  rw [← p.ratio,exp_sub,exp_log (p.gp _),exp_log (p.basep _),
    mul_div_cancel₀ _ (p.basep _).ne']

theorem quad_slope {x y : ℝ} (hx : -p.a ≤ x) (hxy : x ≤ y) :
    0.45*(y-x) ≤ p.quad x-p.quad y := by
  have hl : 0.45 ≤ 1+p.ξ*(x+y)/2 := by
    have h := mul_le_mul_of_nonneg_left (show -1.1 ≤ x+y by linarith [p.au]) p.xp.le
    linarith [p.xu]
  unfold quad
  linarith [mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hxy)]

theorem quad_edges : p.quad p.a = log (1-p.ε) ∧ p.quad (-p.a) = log (1+p.ε) := by
  simpa only [quad,neg_neg,neg_sq] using p.edge_identity

end Edge

end
end V8.RealModel
