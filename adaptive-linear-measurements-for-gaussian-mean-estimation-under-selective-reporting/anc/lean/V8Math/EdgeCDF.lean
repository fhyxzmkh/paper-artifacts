import V8Math.EdgeLaw
import V8Math.EdgeChi

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Edge

variable (p : Edge)

def K (x : ℝ) := cdf (gaussianReal 0 p.ν) x - cdf p.law x

theorem K_cont : Continuous p.K := (gaussian_full _ p.νp).cont.sub p.full.cont

theorem K_left (x : ℝ) : p.K x = -(∫ y in Iic x, p.diff y) := by
  let _ := p.law_prob
  rw [K,cdf_eq_real,cdf_eq_real,p.ref_real measurableSet_Iic,p.law_real measurableSet_Iic]
  unfold f
  rw [integral_add p.gi.integrableOn p.di.integrableOn]
  ring

theorem K_right (x : ℝ) : p.K x = ∫ y in Ioi x, p.diff y := by
  have h := integral_add_compl (measurableSet_Iic (a := x)) p.di
  rw [compl_Iic,p.diff_zero] at h
  rw [p.K_left]
  linarith

theorem K_cauchy (x : ℝ) : |p.K x| ≤ 2*√(p.J*p.tailMass) := by
  have he := le_sqrt_of_sq_le p.err_cauchy
  rw [p.K_right]
  refine abs_integral_le_integral_abs.trans ?_
  have hi : 0 ≤ᵐ[volume] (fun x => |p.diff x|) := ae_of_all _ fun x => abs_nonneg _
  exact (setIntegral_le_integral p.di.abs hi).trans (p.diff_L1.trans
    (mul_le_mul_of_nonneg_left he (by norm_num)))

theorem K_core {x : ℝ} (hx : |x| ≤ p.B) :
    p.K x ^ 2 / p.g x ≤ (144*p.J/p.B)*exp (-|p.r x|/2) := by
  have hr : p.r x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos p.bp.le (sub_nonpos.mpr hx)
  rw [abs_of_nonpos hr,neg_neg,div_le_iff₀ (p.gp x)]
  have hh := pow_le_pow_left₀ (abs_nonneg _) (p.K_cauchy x) 2
  rw [sq_abs,mul_pow,sq_sqrt (mul_nonneg p.Jp p.tailMass_bound.1)] at hh
  apply hh.trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (show p.tailMass ≤ 12*phi p.B/p.B from p.outer_bound) p.Jp) (sq_nonneg (2:ℝ))).trans
  have hb := p.bp
  have he := mul_le_mul_of_nonneg_left (p.core_inverse hx) p.Jp
  field_simp
  linarith

theorem K_cost_meas : Measurable (cdfCost p.ν p.law) :=
  ((p.K_cont.pow 2).div p.gc (fun x => (p.gp x).ne')).measurable

theorem K_cost_nn (x : ℝ) : 0 ≤ cdfCost p.ν p.law x := div_nonneg (sq_nonneg _) (p.gp x).le

end Edge

end
end V8.RealModel
