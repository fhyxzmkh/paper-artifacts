import V8Math.EdgeCauchy

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Edge

variable (p : Edge)

theorem diff_L1 : (∫ x, |p.diff x|) ≤ 2*(∫ x, |p.err x|) := by
  have hi : Integrable (fun x => |p.err x| + |p.k| * p.inner x) :=
    p.err_L1.1.abs.add (p.ii.const_mul _)
  have h := integral_mono p.di.abs hi (fun x => by
    change |p.err x-p.k*p.inner x| ≤ |p.err x| + |p.k| * p.inner x
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (p.inner_nn x)])
  rw [integral_add p.err_L1.1.abs (p.ii.const_mul _),integral_const_mul] at h
  apply h.trans
  change (∫ x, |p.err x|) + |p.k| * p.mass ≤ _
  rw [k,abs_div,abs_of_pos p.mass_pos,div_mul_cancel₀ _ p.mass_pos.ne']
  linarith [abs_integral_le_integral_abs (μ := volume) (f := p.err)]

theorem chi_point (x : ℝ) :
    p.diff x^2/p.g x = p.err x^2/p.g x + p.k^2*p.inner x := by
  by_cases hx : x ∈ p.core
  · rw [diff,p.err_zero hx,inner,indicator_of_mem hx]
    have h := p.gp x
    field_simp
    ring
  · rw [p.diff_outside (lt_of_not_ge hx),inner,indicator_of_notMem hx,mul_zero,add_zero]

theorem chi_int : Integrable (fun x => p.diff x^2/p.g x) := by
  simp_rw [p.chi_point]
  exact p.err_chi.1.add (p.ii.const_mul _)

theorem chi_bound : (∫ x, p.diff x^2/p.g x) ≤ 5*p.J := by
  simp_rw [p.chi_point]
  rw [integral_add p.err_chi.1 (p.ii.const_mul _),integral_const_mul]
  change p.J+p.k^2*p.mass ≤ _
  have h := pow_le_pow_left₀ (abs_nonneg _) p.k_cauchy 2
  rw [sq_abs,mul_pow,Real.sq_sqrt (mul_nonneg p.Jp p.tailMass_bound.1)] at h
  have hu := p.tailMass_bound.2.trans p.mass_bound.2
  linarith [mul_le_mul_of_nonneg_left hu p.Jp,
    mul_le_mul_of_nonneg_left p.mass_bound.2 (sq_nonneg p.k)]

theorem J_bound : p.J ≤ 2^30*p.ε^2*phi p.B/p.B^5 := by
  apply p.err_chi.2.trans
  rw [t]
  have hb := p.bp
  have hs := pow_le_pow_left₀ p.ap.le p.ae 2
  have hh := mul_le_mul_of_nonneg_right hs (phi_pos p.B).le
  field_simp
  linarith

end Edge

end
end V8.RealModel
