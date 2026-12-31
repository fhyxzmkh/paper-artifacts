import V8Math.RayKernel

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Edge

variable (p : Edge)

theorem ray_mass {b A : ℝ} (hb : 0 < b) (hA : 0 ≤ A) {f : ℝ → ℝ} (mf : Measurable f)
    (h : ∀ x, |f x| ≤ A*exp (-|p.r x|/b)) :
    Integrable f ∧ (∫ x, |f x|) ≤ 4*b*A/p.B := by
  have hh (x : ℝ) : |f x| ≤ A*exp (-(p.B/b)*|(|x|-p.B)|) := by
    have ht := h x
    rw [r,abs_mul,abs_of_pos p.bp] at ht
    convert ht using 3
    ring
  obtain ⟨hi,hu⟩ := rayKernel_bound (div_pos p.bp hb) p.B hA mf hh
  refine ⟨hi,hu.trans_eq ?_⟩
  rw [div_div_eq_mul_div]
  ring

theorem err_L1 :
    Integrable p.err ∧ (∫ x, |p.err x|) ≤ 65536*p.t*phi p.B/p.B := by
  have hp := p.tp
  have ht := phi_pos p.B
  have h := p.ray_mass (b := 2) (by norm_num)
    (show 0 ≤ 8192*p.t*phi p.B by positivity) p.errc.measurable (fun x => by
      rcases le_total p.B |x| with hx|hx
      · rw [abs_of_nonneg (p.rp hx)]
        exact p.err_tail hx
      · rw [p.err_zero hx,abs_zero]
        positivity)
  exact ⟨h.1,h.2.trans_eq (by ring)⟩

theorem err_chi :
    Integrable (fun x => p.err x^2/p.g x) ∧
    (∫ x, p.err x^2/p.g x) ≤ 268435456*p.t^2*phi p.B/p.B := by
  have ht := phi_pos p.B
  have hm : Measurable (fun x => p.err x^2/p.g x) := ((p.errc.pow 2).div p.gc (fun x => (p.gp x).ne')).measurable
  have h := p.ray_mass (b := 4) (by norm_num)
    (show 0 ≤ (4096*p.t)^2*phi p.B by positivity) hm (fun x => by
      rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (p.gp x).le)]
      rcases le_total p.B |x| with hx|hx
      · rw [abs_of_nonneg (p.rp hx)]
        exact p.err_ratio hx
      · rw [p.err_zero hx]
        simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div]
        positivity)
  refine ⟨h.1,?_⟩
  have hu := h.2
  simp_rw [fun x => abs_of_nonneg (div_nonneg (sq_nonneg (p.err x)) (p.gp x).le)] at hu
  exact hu.trans_eq (by ring)

end Edge

end
end V8.RealModel
