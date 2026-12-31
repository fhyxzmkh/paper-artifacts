import V8Math.RayAverage
import V8Math.EdgeCauchy

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {a : ℝ} {f g : ℝ → ℝ}

theorem ray_weighted (b : Bool) (ha : 0 < a) (mf : Measurable f)
    (hg : ∀ x, 0 < g x) (hj : Integrable (fun x => f x^2/g x)) (y : ℝ)
    (hl : ∀ x ∈ raySide b y, g x ≤ g y*(rayKernel a y x)^2) :
    (∫ x in raySide b y, f x)^2/g y ≤ rayAverage b a (fun x => f x^2/g x) y/a := by
  let W := rayKernel a y
  let S := raySide b y
  have hp (x : ℝ) : 0 < W x := exp_pos _
  have hk : Integrable (fun x => f x^2/g x * W x) (volume.restrict S) := by
    apply hj.integrableOn.mul_bdd (c := 1) (rayKernel_meas a y).aestronglyMeasurable
    apply ae_of_all
    intro x
    rw [Real.norm_of_nonneg (hp x).le]
    exact rayKernel_le ha x y
  have hm (x : ℝ) (hx : x ∈ S) : f x^2/W x ≤ g y*(f x^2/g x * W x) := by
    have hgx := hg x
    have hw := hp x
    field_simp
    rw [mul_assoc,mul_comm (W x ^ 2)]
    exact mul_le_mul_of_nonneg_left (hl x hx) (sq_nonneg _)
  have hi : Integrable (fun x => f x^2/W x) (volume.restrict S) := by
    apply (hk.const_mul (g y)).mono' ((mf.pow_const 2).div (rayKernel_meas a y)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (side_meas b y)] with x hx
    change ‖f x^2/W x‖ ≤ _
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hp _).le)]
    exact hm x hx
  have ht := weighted_abs_integral mf (rayKernel_meas a y) hp
    (rayKernel_mass ha y).1.integrableOn hi
  have hu := setIntegral_mono_on hi (hk.const_mul (g y)) (side_meas b y) hm
  rw [integral_const_mul] at hu
  rw [raySide_mass ha] at ht
  rw [div_le_iff₀ (hg _)]
  refine (sq_le_sq.mpr (abs_integral_le_integral_abs.trans (le_abs_self _))).trans
    (ht.trans ((mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 1/a)).trans_eq ?_))
  unfold rayAverage W S
  ring

end
end V8.RealModel
