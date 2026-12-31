import V8Math.TravelIntegral

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {μ ε : ℝ} {v : NNReal} {R : Measure ℝ}

theorem InBand.integrable (hr : InBand μ ε R) (he : ε ≤ 1) {f : ℝ → ℝ}
    (hf : Integrable f (gaussianReal μ 1)) : Integrable f R := by
  obtain ⟨_,w,mw,hw,rfl⟩ := hr
  rw [integrable_withDensity_iff mw.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply hf.mul_bdd (c := 1+ε) mw.ennreal_ofReal.ennreal_toReal.aestronglyMeasurable
  filter_upwards [hw] with x hx
  have h : 0 ≤ w x := (sub_nonneg.mpr he).trans hx.1
  rw [ENNReal.toReal_ofReal h,Real.norm_of_nonneg h]
  exact hx.2

theorem InBand.second (hr : InBand μ ε R) (he : ε ≤ 1) :
    MemLp (fun x => x) 2 R :=
  (memLp_two_iff_integrable_sq measurable_id'.aestronglyMeasurable).mpr
    (hr.integrable he (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq)

theorem InBand.displacement (hr : InBand μ ε R) (he : ε < 1) (hv : 0 < v) :
    MemLp (fun x => transportMap (gaussianReal 0 v) R x-x) 2 (gaussianReal 0 v) :=
  ((hr.second he.le).comp_measurePreserving ((gaussian_full _ hv).preserving
    (hr.full he))).sub (memLp_id_gaussianReal' _ (by norm_num))

def cdfCost (v : NNReal) (R : Measure ℝ) (t : ℝ) :=
  (cdf (gaussianReal 0 v) t-cdf R t)^2/gaussianPDFReal 0 v t

theorem InBand.transport_sq (hr : InBand μ ε R) (he : ε < 1) (hv : 0 < v)
    (hk : Integrable (cdfCost v R)) :
    (∫ x, (transportMap (gaussianReal 0 v) R x-x)^2 ∂gaussianReal 0 v) ≤
      4*∫ t, cdfCost v R t := by
  have hd := (hr.displacement he hv).integrable_sq
  refine travel_bound (gaussian_full 0 hv) (hr.full he)
    (fun t => gaussianPDFReal_pos 0 v t hv.ne') hd ?_ ?_ hk
  · generalize hh : (fun x => (transportMap (gaussianReal 0 v) R x-x)^2) = f at hd
    rw [gaussianReal_of_var_ne_zero _ hv.ne',integrable_withDensity_iff
      (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hd
    simp only [← hh,toReal_gaussianPDF] at hd
    exact hd
  · rw [integral_gaussianReal_eq_integral_smul hv.ne']
    exact integral_congr_ae (ae_of_all _ fun t => mul_comm _ _)

end
end V8.RealModel
