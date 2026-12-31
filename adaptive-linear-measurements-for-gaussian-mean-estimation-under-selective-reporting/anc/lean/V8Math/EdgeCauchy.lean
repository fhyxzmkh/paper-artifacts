import V8Math.EdgeNormalize
import V8Math.PilotGood

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem weighted_abs_integral {f g : ℝ → ℝ} {P : Measure ℝ} (mf : Measurable f)
    (mg : Measurable g) (hg : ∀ x, 0 < g x) (hi : Integrable g P)
    (hj : Integrable (fun x => f x^2/g x) P) :
    (∫ x, |f x| ∂P)^2 ≤ (∫ x, f x^2/g x ∂P)*(∫ x, g x ∂P) := by
  have ma : Measurable (fun x => |f x| / √(g x)) := by fun_prop
  have ha (x : ℝ) : (|f x| / √(g x))^2 = f x^2/g x := by
    rw [div_pow,sq_abs,Real.sq_sqrt (hg x).le]
  have hb (x : ℝ) : √(g x)^2 = g x := Real.sq_sqrt (hg x).le
  have la := (memLp_two_iff_integrable_sq ma.aestronglyMeasurable (μ := P)).mpr
    (by simp_rw [ha];exact hj)
  have lb := (memLp_two_iff_integrable_sq mg.sqrt.aestronglyMeasurable (μ := P)).mpr
    (by simp_rw [hb];exact hi)
  have h := integral_cauchy la lb
  simp_rw [fun x => div_mul_cancel₀ |f x| (sqrt_pos.mpr (hg x)).ne',ha,hb] at h
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow,Real.sq_sqrt (integral_nonneg (fun x =>
    div_nonneg (sq_nonneg _) (hg x).le)),Real.sq_sqrt (integral_nonneg (fun x => (hg x).le))] at hh
  exact hh

namespace Edge

variable (p : Edge)

def J := ∫ x, p.err x^2/p.g x
def tailMass := ∫ x in p.coreᶜ, p.g x

theorem Jp : 0 ≤ p.J := integral_nonneg (fun x => div_nonneg (sq_nonneg _) (p.gp x).le)

theorem tailMass_bound : 0 ≤ p.tailMass ∧ p.tailMass ≤ p.mass := by
  have h := integral_add_compl p.mc p.gi
  rw [p.g_one,← integral_indicator p.mc] at h
  change p.mass+p.tailMass = _ at h
  constructor <;> linarith [p.mass_bound.1,p.mass_bound.2]

theorem err_cauchy : (∫ x, |p.err x|)^2 ≤ p.J*p.tailMass := by
  have h := weighted_abs_integral p.errc.measurable p.gc.measurable p.gp
    (p.gi.integrableOn (s := p.coreᶜ)) p.err_chi.1.integrableOn
  have he : (∫ x in p.coreᶜ, |p.err x|) = ∫ x, |p.err x| := by
    rw [← integral_indicator p.mc.compl]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    by_cases hx : x ∈ p.core
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hx)]
      exact (show |p.err x| = 0 by rw [p.err_zero hx,abs_zero]).symm
    · exact indicator_of_mem hx _
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_right (setIntegral_le_integral p.err_chi.1
    (ae_of_all _ fun x => div_nonneg (sq_nonneg _) (p.gp x).le)) p.tailMass_bound.1)

theorem k_cauchy : |p.k| ≤ 2*√(p.J*p.tailMass) := by
  have ha := abs_integral_le_integral_abs (μ := volume) (f := p.err)
  have he := ha.trans (le_sqrt_of_sq_le p.err_cauchy)
  rw [k,abs_div,abs_of_pos p.mass_pos,div_le_iff₀ p.mass_pos]
  nlinarith [mul_le_mul_of_nonneg_left p.mass_bound.1 (sqrt_nonneg (p.J*p.tailMass))]

end Edge

end
end V8.RealModel
