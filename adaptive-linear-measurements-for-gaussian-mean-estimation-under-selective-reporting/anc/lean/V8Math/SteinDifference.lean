import V8Math.SteinFlux

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Topology

namespace RampField

variable {I : Type} [Fintype I] (r : RampField I) {d : ℝ}

theorem kernel_difference (hd : 0 < d) (i : I) {f : (I → ℝ) → ℝ}
    (mf : Measurable f) (hf : UniformBound f) :
    HasDerivAt (fun a : ℝ => ∫ x, f (x+a • unitRow i)*r.kernel d i x ∂r.law d)
      (∫ x, f x*x i ∂r.law d) 0 := by
  let F := fun a (x : I → ℝ) => f x*fluxShift (r.level i) d a (x i)
  let G := fun a (x : I → ℝ) => f x*fluxRate (r.level i) d a (x i)
  have he : (fun a : ℝ => ∫ x, f (x+a • unitRow i)*r.kernel d i x ∂r.law d) =
      fun a => ∫ x, F a x ∂r.law d := funext fun a => r.kernel_shift d i a mf
  have hz : F 0 = fun x => f x*r.kernel d i x := by
    ext x;simp [F,kernel,fluxShift,millKappa]
  have hg : G 0 = fun x => f x*x i := by
    ext x;simp [G,fluxRate,ramp_shift_zero (r.bound i)]
  have mf' (a) : Measurable (F a) :=
    mf.mul ((fluxShift_meas (r.bound i) d a).comp (measurable_pi_apply i))
  have mg : Measurable (G 0) := by rw [hg];exact mf.mul (measurable_pi_apply i)
  have hi : Integrable (F 0) (r.law d) := by
    rw [hz]
    exact (hf.mul (r.kernel_bound hd i)).integrable (mf.mul (r.kernel_meas d i))
  obtain ⟨M,hM,hf'⟩ := hf
  have hj : Integrable (fun x => M*rampMajorant (r.level i) d (x i)) (r.law d) :=
    ((r.eval d i).integrable_comp_of_integrable (rampMajorant_int (r.bound i) d)).const_mul M
  have hb (x : I → ℝ) (a : ℝ) (ha : a ∈ Ioo (-1:ℝ) 1) :
      ‖G a x‖ ≤ M*rampMajorant (r.level i) d (x i) := by
    unfold G
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hf' x) (r.kernel_rate_bound (abs_lt.mpr ha).le i x) (abs_nonneg _) hM
  rw [he,← hg]
  have ht : Ioo (-1:ℝ) 1 ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G) ht
    (Eventually.of_forall (fun a => (mf' a).aestronglyMeasurable)) hi mg.aestronglyMeasurable
    (ae_of_all _ hb) hj (ae_of_all _ fun x a _ =>
      (flux_derivative (r.bound i) d (x i) a).const_mul (f x))).2

end RampField

end
end V8.RealModel
