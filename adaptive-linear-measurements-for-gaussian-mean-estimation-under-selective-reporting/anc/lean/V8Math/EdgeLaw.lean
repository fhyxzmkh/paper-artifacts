import V8Math.EdgeNormalize
import V8Math.WitnessLaw

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Edge

variable (p : Edge)

def law := volume.withDensity (fun y => ENNReal.ofReal (p.f y))
def β := ∫ y, y ∂p.law
def X := p.law.map (fun y => y + -p.β)

theorem law_prob : IsProbabilityMeasure p.law := by
  constructor
  rw [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal p.fi (ae_of_all _ fun y => (p.fp y).le),
    p.f_one,ENNReal.ofReal_one]

theorem density_ratio {μ : ℝ} {v : NNReal} (hv : 0 < v) :
    p.law = (gaussianReal μ v).withDensity
      (fun y => ENNReal.ofReal (p.f y / gaussianPDFReal μ v y)) := by
  have hm : Measurable (fun y => p.f y / gaussianPDFReal μ v y) := p.fm.div (measurable_gaussianPDFReal μ v)
  rw [law,gaussianReal_of_var_ne_zero _ hv.ne',
    ← withDensity_mul _ (measurable_gaussianPDF _ _) hm.ennreal_ofReal]
  apply withDensity_congr_ae
  apply ae_of_all
  intro y
  simp only [Pi.mul_apply,gaussianPDF,← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    mul_div_cancel₀ _ (gaussianPDFReal_pos _ _ _ hv.ne').ne']

theorem band : InBand p.h p.ε p.law := by
  refine ⟨p.law_prob,fun y => p.f y / p.base y,p.fm.div p.basec.measurable,
    ae_of_all _ (fun y => ?_),p.density_ratio zero_lt_one⟩
  exact ⟨(le_div_iff₀ (p.basep y)).mpr (p.f_band _).1,
    (div_le_iff₀ (p.basep y)).mpr (p.f_band _).2⟩

theorem full : FullCDF p.law := p.band.full (by linarith [p.eu])

theorem X_band : InBand (p.h-p.β) p.ε p.X := p.band.translate (-p.β)

theorem id_int : Integrable (fun x => x) p.law := by
  let _ := p.law_prob
  exact (p.band.second (by linarith [p.eu])).integrable (by norm_num)

theorem X_mean : (∫ y, y ∂p.X) = 0 := by
  let _ := p.law_prob
  rw [X,integral_map (measurable_id'.add_const _).aemeasurable measurable_id'.aestronglyMeasurable,
    integral_add p.id_int (integrable_const _),integral_const,probReal_univ,one_smul]
  exact add_neg_cancel p.β

theorem law_real {s : Set ℝ} (hs : MeasurableSet s) :
    p.law.real s = ∫ y in s, p.f y := by
  rw [Measure.real_def,law,withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal p.fi.integrableOn (ae_of_all _ fun y => (p.fp y).le),
    ENNReal.toReal_ofReal (integral_nonneg (fun y => (p.fp y).le))]

theorem ref_real {s : Set ℝ} (_hs : MeasurableSet s) :
    (gaussianReal 0 p.ν).real s = ∫ y in s, p.g y := by
  rw [Measure.real_def,gaussianReal_apply_eq_integral _ p.νp.ne',
    ENNReal.toReal_ofReal (integral_nonneg (fun y => gaussianPDFReal_nonneg _ _ y))]
  rfl

end Edge

end
end V8.RealModel
