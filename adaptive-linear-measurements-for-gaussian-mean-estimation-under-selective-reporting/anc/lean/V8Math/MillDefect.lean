import V8Math.MillTail
import V8Math.GainScalar

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem mill_abs_third : (∫ x, |x|^3 ∂standardG) = 2*capBiasUnit := by
  have he (x : ℝ) : |x|^3 = x^3*signStep x := by
    rw [pow_succ, sq_abs,← sign_abs_identity]
    ring
  simp_rw [he,signStep_third]

theorem root_pair {f g F : ℝ → ℝ} (mf : Measurable f) (mg : Measurable g)
    (hf : Integrable f standardG) (hg : Integrable g standardG)
    (hf' : ∀ x, 0 ≤ f x) (hg' : ∀ x, 0 ≤ g x) (hF : ∀ x, 0 ≤ F x)
    (he : ∀ x, F x^2 = f x*g x) :
    (∫ x, F x ∂standardG) ≤ √((∫ x, f x ∂standardG)*(∫ x, g x ∂standardG)) := by
  have hl {w : ℝ → ℝ} (mw : Measurable w) (hw : Integrable w standardG)
      (hp : ∀ x, 0 ≤ w x) : MemLp (fun x => √(w x)) 2 standardG := by
    apply (memLp_two_iff_integrable_sq mw.sqrt.aestronglyMeasurable).mpr
    simp_rw [fun x => Real.sq_sqrt (hp x)]
    exact hw
  have hh (x) : √(f x)*√(g x) = F x := by
    rw [← Real.sqrt_mul (hf' x),← he,Real.sqrt_sq (hF x)]
  have hs := integral_cauchy (hl mf hf hf') (hl mg hg hg')
  simp_rw [hh,fun x => Real.sq_sqrt (hf' x),fun x => Real.sq_sqrt (hg' x)] at hs
  rw [Real.sqrt_mul (integral_nonneg hf')]
  exact (le_abs_self _).trans hs

variable {h : ℝ → ℝ}

theorem mill_second_defect (hh : BandShape h) :
    (∫ x, x^2 * |h x-signStep x| ∂standardG) ≤
      2*capBiasUnit*√(1-shapeBias h) := by
  let D := fun x => |h x-signStep x|
  have md := hh.delta_meas
  have hi : Integrable (fun x => |x|^3) standardG := by
    simp_rw [← abs_pow]
    exact std_fourLp.int_cube.abs
  have hj := hh.delta_weight.mul_integrable md hi
  have hk := hh.delta_weight.mul_integrable md std_fourLp.integrable.abs
  have h₁ : (∫ x, |x|^3*D x ∂standardG) ≤ 4*capBiasUnit := by
    have h₂ := integral_mono hj (hi.mul_const 2) (fun x => mul_le_mul_of_nonneg_left
      ((abs_sub (h x) (signStep x)).trans (by linarith [hh.bound x,signStep_bound x]
        : |h x|+|signStep x| ≤ 2)) (by positivity))
    rw [integral_mul_const,mill_abs_third] at h₂
    exact h₂.trans_eq (by ring)
  have mx : Measurable (fun x : ℝ => |x|) := continuous_id'.abs.measurable
  have m (k : ℕ) := ((mx.pow_const k).mul md)
  have h₃ := root_pair (f := fun x => |x| * |h x-signStep x|) (g := fun x => |x|^3*|h x-signStep x|)
    (F := fun x => x^2*D x) (mx.mul md) (m 3) hk hj
    (fun x => by positivity) (fun x => by positivity) (fun x => by unfold D; positivity)
    (fun x => by
      unfold D
      rw [mul_mul_mul_comm (|x|) (|h x-signStep x|),← pow_succ',show 3+1=2*2 by rfl,
        pow_mul,sq_abs]
      ring)
  rw [hh.delta_first] at h₃
  apply h₃.trans
  have hp := biasUnit_pos
  have hm : 0 ≤ 1-shapeBias h := sub_nonneg.mpr ((le_abs_self _).trans hh.bias_bound)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt hm]
  exact (mul_le_mul_of_nonneg_left h₁ (mul_nonneg hp.le hm)).trans_eq (by ring)

end
end V8.RealModel
