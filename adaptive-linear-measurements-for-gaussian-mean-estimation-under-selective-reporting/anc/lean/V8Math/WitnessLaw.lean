import V8Math.WitnessDensity
import V8Math.SignMoments

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace ThreePiece

theorem weight_bdd (x : ℝ) : ‖weight x‖ ≤ 1.5 := by
  rw [Real.norm_of_nonneg (weight_pos x).le]
  linarith [(weight_band x).2]

theorem finite_law : IsFiniteMeasure law := by
  have hi : Integrable weight latent := Integrable.of_bound weight_meas.aestronglyMeasurable 1.5
    (ae_of_all _ weight_bdd)
  exact isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral

theorem law_integrable {f : ℝ → ℝ} (hf : Integrable f latent) : Integrable f law := by
  rw [law,integrable_withDensity_iff weight_meas.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (weight_pos _).le]
  exact hf.mul_bdd weight_meas.aestronglyMeasurable (ae_of_all _ weight_bdd)

theorem law_split {f : ℝ → ℝ} (hf : Integrable f law) :
    (∫ x, f x ∂law) = 1.5*(∫ x in leftSet, f x ∂latent) +
      0.5*(∫ x in rightSet, f x ∂latent) + factor*(∫ x in innerSet, f x ∂refLaw) := by
  have hm : MeasurableSet (leftSet ∪ rightSet) := measurableSet_Iio.union measurableSet_Ioi
  rw [← integral_add_compl hm hf,complement_center,setIntegral_union disjoint_tails
    measurableSet_Ioi hf.integrableOn hf.integrableOn,restrict_left,restrict_right,restrict_center,
    integral_smul_measure,integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal factor_pos.le,ENNReal.toReal_ofReal (show (0:ℝ) ≤ 1.5 by norm_num),
    ENNReal.toReal_ofReal (show (0:ℝ) ≤ 0.5 by norm_num)]
  rfl

theorem center_mass : factor*inside = 1-outside :=
  div_mul_cancel₀ _ (show inside ≠ 0 by linarith [inside_bounds.1])

theorem law_prob : IsProbabilityMeasure law := by
  let _ := finite_law
  have h := law_split (integrable_const (1:ℝ))
  simp only [integral_const,smul_eq_mul,mul_one,Measure.real_def,
    Measure.restrict_apply_univ] at h
  change law.real univ = 1.5*latent.real leftSet+0.5*latent.real rightSet+
    factor*refLaw.real innerSet at h
  rw [left_moments.1,right_moments.1,inside_moments.1,center_mass,outside] at h
  constructor
  apply (ENNReal.toReal_eq_one_iff _).mp
  change law.real univ = 1
  linarith

theorem law_band : InBand 0.3 (1/2) law :=
  ⟨law_prob,weight,weight_meas,ae_of_all _ weight_band,rfl⟩

theorem id_int : Integrable (fun y => y) law :=
  law_integrable ((memLp_id_gaussianReal' 2 (by norm_num)).integrable (by norm_num))

theorem law_mean : (∫ x, x ∂law) = bias := by
  rw [law_split id_int,outside_moments.1,inside_moments.2,bias,mul_assoc]

def centered := law.map (fun x => x + -bias)
theorem centered_band : InBand (0.3-bias) (1/2) centered := law_band.translate (-bias)

theorem centered_mean : (∫ x, x ∂centered) = 0 := by
  let _ := law_prob
  rw [centered,integral_map (measurable_id'.add_const _).aemeasurable
    measurable_id'.aestronglyMeasurable,integral_add id_int (integrable_const _),
    law_mean,integral_const,probReal_univ,one_smul,add_neg_cancel]

end ThreePiece

end
end V8.RealModel
