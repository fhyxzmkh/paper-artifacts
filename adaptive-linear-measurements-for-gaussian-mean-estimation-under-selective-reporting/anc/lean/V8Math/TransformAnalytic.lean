import V8Math.CapInteger
import Mathlib.Analysis.Calculus.ParametricIntegral

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Topology

variable {f : ℝ → ℂ}

theorem exp_linear_majorant {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) (x : ℝ) :
    ‖Complex.exp (z*x)‖ ≤ Real.exp |R*x| := by
  have h0 := (norm_nonneg z).trans hz
  rw [Complex.norm_exp,abs_mul,abs_of_nonneg h0]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ ‖z*x‖ := Complex.re_le_norm _
    _ = ‖z‖*|x| := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    _ ≤ _ := mul_le_mul_of_nonneg_right hz (abs_nonneg x)

theorem exp_linear_lp (z : ℂ) : MemLp (fun x : ℝ => Complex.exp (z*x)) 2 standardG := by
  apply (gaussian_exp_abs_lp ‖z‖).mono' (by fun_prop)
  exact ae_of_all _ (exp_linear_majorant (le_refl ‖z‖))

theorem exp_deriv_majorant {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) (x : ℝ) :
    ‖Complex.exp (z*x) * (x:ℂ)‖ ≤ Real.exp |(R+1)*x| := by
  have h0 := (norm_nonneg z).trans hz
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hh := mul_le_mul (exp_linear_majorant hz x)
    (show |x| ≤ Real.exp |x| by linarith [Real.add_one_le_exp |x|])
    (abs_nonneg x) (Real.exp_pos _).le
  rw [← Real.exp_add,abs_mul,abs_of_nonneg h0] at hh
  rwa [abs_mul,abs_of_nonneg (by positivity : 0 ≤ R+1),add_mul,one_mul]

theorem weighted_mgf_differentiable (hf : MemLp f 2 standardG) :
    Differentiable ℂ (fun z => ∫ x, f x * Complex.exp (z*x) ∂standardG) := by
  intro z
  let R := ‖z‖+1
  let F := fun (w : ℂ) (x : ℝ) => f x * Complex.exp (w*x)
  let F' := fun (w : ℂ) (x : ℝ) => f x * (Complex.exp (w*x) * (x:ℂ))
  let b := fun x => ‖f x‖ * Real.exp |(R+1)*x|
  have hb : Integrable b standardG := hf.norm.integrable_mul (gaussian_exp_abs_lp _)
  have hi (w : ℂ) : Integrable (F w) standardG := hf.integrable_mul (exp_linear_lp w)
  have hm : AEStronglyMeasurable (F' z) standardG :=
    hf.aestronglyMeasurable.mul (by fun_prop)
  have hu : ∀ᵐ x ∂standardG, ∀ w ∈ Metric.ball (0:ℂ) R, ‖F' w x‖ ≤ b x := by
    apply ae_of_all
    intro x w hw
    rw [Metric.mem_ball,dist_zero_right] at hw
    unfold F' b
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (exp_deriv_majorant hw.le x) (norm_nonneg _)
  have hd : ∀ᵐ x ∂standardG, ∀ w ∈ Metric.ball (0:ℂ) R,
      HasDerivAt (fun a => F a x) (F' w x) w := by
    apply ae_of_all
    intro x w _
    simpa only [one_mul] using
      (((hasDerivAt_id' w).mul_const (x:ℂ)).cexp.const_mul (f x))
  have hs : Metric.ball (0:ℂ) R ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds (by
    rw [Metric.mem_ball,dist_zero_right]
    unfold R
    linarith)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') hs
    (Eventually.of_forall fun w => (hi w).aestronglyMeasurable) (hi z) hm hu hb hd).2.differentiableAt

theorem scalarTransform_differentiable (hf : MemLp f 2 standardG) :
    Differentiable ℂ (scalarTransform f) := by
  have he : scalarTransform f =
      fun z => (∫ x, f x * Complex.exp (z*x) ∂standardG) / Complex.exp (z^2/2) := by
    funext z
    simp only [scalarTransform,complexShift,Complex.exp_sub,← mul_div_assoc,integral_div]
  rw [he]
  exact (weighted_mgf_differentiable hf).div (by fun_prop) (fun _ => Complex.exp_ne_zero _)

end
end V8.RealModel
