import V8Math.SquareCosts

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {h f : ℝ → ℝ} {ε a b : ℝ}

theorem shape_contrast (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1)
    (hf : Integrable f standardG) :
    (∫ x, f x ∂shapeLaw ε h) - (∫ x, f x ∂shapeLaw ε signStep) =
      ε * ∫ x, (f x-f 0)*(h x-signStep x) ∂standardG := by
  let g := fun x => f x-f 0
  have hi : Integrable g standardG := hf.sub (integrable_const _)
  have h1 := hh.uniform.mul_integrable hh.meas hi
  have h2 := sign_shape.uniform.mul_integrable signStep_meas hi
  have heq : (∫ x, g x ∂shapeLaw ε h) - (∫ x, g x ∂shapeLaw ε signStep) =
      ε * ∫ x, g x*(h x-signStep x) ∂standardG := by
    rw [hh.expect he hi,sign_shape.expect he hi]
    simp_rw [mul_sub]
    rw [integral_sub h1 h2]
    ring
  let _ := hh.prob he
  let _ := sign_shape.prob he
  unfold g at heq
  rw [integral_sub (hh.integrable he hf) (integrable_const _),
    integral_sub (sign_shape.integrable he hf) (integrable_const _),
    integral_const,integral_const,probReal_univ,probReal_univ,one_smul,
    sub_sub_sub_cancel_right] at heq
  exact heq

def stepCost (a b ε r : ℝ) :=
  ε*(a*(capBiasUnit*(1-r))+b*(capBiasUnit*(1-r)/ε+30*ε^4))

theorem shape_step (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) (hp : 0 < ε)
    (mf : Measurable f) (hb : 0 ≤ b) (hf : ∀ x, |f x-f 0| ≤ a*|x|+b*x^2) :
    |(∫ x, f x ∂shapeLaw ε h) - (∫ x, f x ∂shapeLaw ε signStep)| ≤
      stepCost a b ε (shapeBias h) := by
  have hi : Integrable (fun x => a*|x|+b*x^2) standardG :=
    (std_fourLp.integrable.abs.const_mul a).add (standardG_memLp.integrable_sq.const_mul b)
  have hg : Integrable (fun x => f x-f 0) standardG :=
    hi.mono' (mf.sub_const _).aestronglyMeasurable (ae_of_all _ hf)
  have hfi : Integrable f standardG := by
    simpa only [Pi.add_def,sub_add_cancel] using hg.add (integrable_const (f 0))
  have hd := hh.delta_weight.mul_integrable hh.delta_meas hi
  have h1 := hh.delta_weight.mul_integrable hh.delta_meas std_fourLp.integrable.abs
  have h2 := hh.delta_weight.mul_integrable hh.delta_meas standardG_memLp.integrable_sq
  rw [shape_contrast hh he hfi,abs_mul,abs_of_pos hp,stepCost]
  apply mul_le_mul_of_nonneg_left _ hp.le
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have hx : Integrable (fun x => (f x-f 0)*(h x-signStep x)) standardG :=
    (hh.uniform.sub sign_shape.uniform).mul_integrable (hh.meas.sub signStep_meas) hg
  have hy (x : ℝ) : ‖(f x-f 0)*(h x-signStep x)‖ ≤ (a*|x|+b*x^2)*|h x-signStep x| := by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (hf _) (abs_nonneg _)
  apply (integral_mono hx.norm hd hy).trans
  have heq (x : ℝ) : (a*|x|+b*x^2)*|h x-signStep x| =
      a*(|x| * |h x-signStep x|)+b*(x^2*|h x-signStep x|) := by ring
  simp_rw [heq]
  rw [integral_add (h1.const_mul _) (h2.const_mul _),integral_const_mul,integral_const_mul,
    hh.delta_first]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hh.delta_second hp) hb)

end
end V8.RealModel
