import V8Math.SmoothSign

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {r : ℝ}

theorem smoothSign_bd (v r : ℝ) : UniformBound (smoothSign v r) :=
  ⟨1,zero_le_one,fun _ => oddGaussianTail_bound _⟩

theorem signKernel_bound (v x : ℝ) (hr : |r| ≤ 0.8) : |signKernel v r x| ≤ 2 := by
  have hp := corrSd_pos hr
  rw [signKernel,abs_div,abs_of_pos hp,abs_of_nonneg (tailSlope_nonneg _),div_le_iff₀ hp]
  exact (tailSlope_bound _).trans (by linarith [biasUnit_bounds.2.2.2,corrSd_lower hr])

theorem signKernelSlope_bound (v x : ℝ) (hr : |r| ≤ 0.8) :
    |signKernelSlope v r x| ≤ 2 := by
  have hp := corrSd_pos hr
  rw [signKernelSlope,abs_div,abs_of_pos (sq_pos_of_pos hp),abs_mul,div_le_iff₀ (sq_pos_of_pos hp)]
  apply le_trans (mul_le_mul hr (tailCurvature_bound _) (abs_nonneg _) (by norm_num))
  nlinarith [corrSd_lower hr]

theorem signChange_bound (v x : ℝ) (hr : |r| ≤ 0.8) :
    |signChange v r x| ≤ 2*|x|+2 := by
  apply (abs_sub _ _).trans
  rw [abs_mul,mul_comm (2:ℝ) |x|]
  exact add_le_add (mul_le_mul_of_nonneg_left (signKernel_bound v x hr) (abs_nonneg _))
    (signKernelSlope_bound v x hr)

theorem smoothSign_cont (v r : ℝ) : Continuous (smoothSign v r) :=
  continuous_iff_continuousAt.mpr fun x => (smoothSign_x v r x).continuousAt

theorem signKernel_cont (v r : ℝ) : Continuous (signKernel v r) :=
  continuous_iff_continuousAt.mpr fun x => (signKernel_x v r x).continuousAt

theorem signKernelSlope_meas (v r : ℝ) : Measurable (signKernelSlope v r) := by
  have hm : Measurable (corrArg v r) := by unfold corrArg; fun_prop
  exact ((hm.mul (tailSlope_meas.comp hm)).neg.const_mul r).div_const _

theorem signChange_meas (v r : ℝ) : Measurable (signChange v r) :=
  (measurable_id'.mul (signKernel_cont v r).measurable).sub (signKernelSlope_meas v r)

theorem signChange_int (v : ℝ) (hr : |r| ≤ 0.8) : Integrable (signChange v r) standardG :=
  (((standardG_memLp.integrable (by norm_num)).abs.const_mul (2:ℝ)).add (integrable_const 2)).mono'
    (signChange_meas v r).aestronglyMeasurable (ae_of_all _ fun x => signChange_bound v x hr)

theorem signChange_stein (v : ℝ) (hr : |r| ≤ 0.8) {f g : ℝ → ℝ}
    (hf : UniformBound f) (hg : UniformBound g) (mg : Measurable g)
    (hd : ∀ x, HasDerivAt f (g x) x) :
    (∫ x, signChange v r x * f x ∂standardG) = ∫ x, signKernel v r x * g x ∂standardG := by
  have mf := (continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)).measurable
  have hb : UniformBound (signKernel v r) := ⟨2,by norm_num,fun x => signKernel_bound v x hr⟩
  have hc : UniformBound (signKernelSlope v r) :=
    ⟨2,by norm_num,fun x => signKernelSlope_bound v x hr⟩
  have mk := (signKernel_cont v r).measurable
  have hi : Integrable (fun x => signKernelSlope v r x * f x) standardG :=
    (hc.mul hf).integrable ((signKernelSlope_meas _ _).mul mf)
  have hj : Integrable (fun x => signKernel v r x * g x) standardG :=
    (hb.mul hg).integrable (mk.mul mg)
  have hk := (hb.mul hf).mul_integrable (mk.mul mf) (standardG_memLp.integrable (by norm_num))
  have h := gaussian_stein ((hb.mul hf).integrable (mk.mul mf)) (hi.add hj) hk
    (fun x => (signKernel_x v r x).mul (hd x))
  simp only [Pi.add_apply] at h
  rw [integral_add hi hj] at h
  simp only [signChange,sub_mul,mul_assoc]
  rw [integral_sub hk hi,h,add_sub_cancel_left]

end
end V8.RealModel
