import V8Math.HalfLikelihood

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {f g : ℝ → ℝ}

theorem gaussian_integrable_density (hf : Integrable f standardG) :
    Integrable (fun x => f x * phi x) := by
  have he : standardG = volume.withDensity (fun x => ENNReal.ofReal (phi x)) :=
    gaussianReal_of_var_ne_zero 0 (by norm_num : (1:NNReal) ≠ 0)
  rw [he,integrable_withDensity_iff phi_cont.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hf
  simp_rw [ENNReal.toReal_ofReal (phi_pos _).le] at hf
  exact hf

theorem gaussian_integrate_parts (hf : Integrable f standardG) (hg : Integrable g standardG)
    (hd : ∀ x, HasDerivAt f (x*f x+g x) x) : (∫ x, g x ∂standardG) = 0 := by
  have h (x : ℝ) : HasDerivAt (fun z => f z * phi z) (g x * phi x) x := by
    convert (hd x).mul (dphi x) using 1
    ring
  have hi := integral_eq_zero_of_hasDerivAt_of_integrable h
    (gaussian_integrable_density hg) (gaussian_integrable_density hf)
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)]
  simp_rw [smul_eq_mul,mul_comm (gaussianPDFReal _ _ _)]
  exact hi

def tailSlope (x : ℝ) := 2*phi x
def raisedTail (x : ℝ) := x*oddGaussianTail x - tailSlope x

theorem tailSlope_eq (x : ℝ) : tailSlope x = capBiasUnit * Real.exp (-x^2/2) :=
  (dOddGaussianTail x).unique (oddGaussianTail_deriv x)

theorem dTailSlope (x : ℝ) : HasDerivAt tailSlope (-(x*tailSlope x)) x := by
  unfold tailSlope
  convert (dphi x).const_mul 2 using 1
  ring

theorem tailSlope_nonneg (x : ℝ) : 0 ≤ tailSlope x :=
  mul_nonneg (by norm_num) (phi_pos _).le

theorem tailSlope_bound (x : ℝ) : tailSlope x ≤ capBiasUnit := by
  rw [tailSlope_eq]
  apply mul_le_of_le_one_right biasUnit_pos.le
  exact Real.exp_le_one_iff.mpr (by nlinarith)

theorem tailSlope_meas : Measurable tailSlope := phi_cont.measurable.const_mul _

theorem tailSlope_lp : MemLp tailSlope 2 standardG :=
  MemLp.of_bound tailSlope_meas.aestronglyMeasurable capBiasUnit
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (tailSlope_nonneg _)];exact tailSlope_bound _)

theorem raisedTail_lp : MemLp raisedTail 2 standardG := by
  have hi : MemLp (fun x => x*oddGaussianTail x) 2 standardG := by
    refine standardG_memLp.mono (measurable_id.mul oddGaussianTail_meas).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (by
        rw [Real.norm_eq_abs]; exact oddGaussianTail_bound _)
  exact hi.sub tailSlope_lp

end
end V8.RealModel
