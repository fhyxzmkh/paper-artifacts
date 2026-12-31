import V8Math.GainFloor
import V8Math.GaussianChange

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def gainTent (t x : ℝ) := max (t-|x|) 0
def halfTent (t : ℝ) := (Ioc 0 t).indicator (fun x => t-x)

theorem gainTent_int {t : ℝ} (ht : 0 ≤ t) : Integrable (gainTent t) standardG := by
  refine Integrable.of_bound (show Continuous (gainTent t) by unfold gainTent;fun_prop).aestronglyMeasurable t
    (Eventually.of_forall fun x => ?_)
  rw [gainTent,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self _ (abs_nonneg _)) ht

theorem halfTent_int (t : ℝ) : Integrable (halfTent t) standardG :=
  ((integrable_const _).sub std_fourLp.integrable).indicator measurableSet_Ioc

theorem halfTent_bound {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, halfTent t x ∂standardG) ≤ stdPeak*(t^2/2) := by
  have hi : Integrable (halfTent t) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      ((continuous_const.sub continuous_id').integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have hn (x : ℝ) : 0 ≤ halfTent t x := by
    rw [halfTent,indicator]
    split
    · exact sub_nonneg.mpr (by exact (show x ∈ Ioc 0 t by assumption).2)
    · exact le_rfl
  have h := integral_mono (gaussian_integrable_density (halfTent_int t))
    (hi.mul_const stdPeak) (fun x => mul_le_mul_of_nonneg_left (stdPeak_bound x)
      (hn x))
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)]
  simp_rw [smul_eq_mul,mul_comm (gaussianPDFReal _ _ _)]
  refine h.trans ?_
  rw [integral_mul_const,halfTent,integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le ht,intervalIntegral.integral_sub intervalIntegrable_const
      (continuous_id'.intervalIntegrable _ _),intervalIntegral.integral_const,
    integral_id,smul_eq_mul]
  exact le_of_eq (by ring)

theorem gainTent_bound {t : ℝ} (ht : 0 ≤ t) :
    2*(∫ x, gainTent t x ∂standardG) ≤ capBiasUnit*t^2 := by
  have he : gainTent t =ᵐ[standardG] fun x => halfTent t x+halfTent t (-x) := by
    filter_upwards [normal_avoid 0] with x hx
    simp only [halfTent,indicator,mem_Ioc,gainTent,max_def,abs_eq_max_neg]
    split_ifs <;> grind
  have hm : Measurable (halfTent t) :=
    (measurable_const.sub measurable_id').indicator measurableSet_Ioc
  have hp : MeasurePreserving (fun x : ℝ => -x) standardG standardG := standardG_neg_preserve
  have hi : Integrable (fun x => halfTent t (-x)) standardG :=
    hp.integrable_comp_of_integrable (halfTent_int t)
  rw [integral_congr_ae he,integral_add (halfTent_int t) hi,← preserved_integral hp hm,
    ← capBiasUnit_density,show phi 0 = stdPeak by simp [phi_eq,stdPeak]]
  linarith only [halfTent_bound ht]

end
end V8.RealModel
