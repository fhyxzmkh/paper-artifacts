import V8Math.FockProjection

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem scalarTransform_one (z : ℂ) :
    scalarTransform (fun _ => 1) z = 1 := by
  simp only [scalarTransform,one_mul,complexShift,Complex.exp_sub,integral_div,complex_exp_moment]
  exact div_self (Complex.exp_ne_zero _)

theorem scalarTransform_zero {f : ℝ → ℂ} :
    scalarTransform f 0 = ∫ x, f x ∂standardG := by simp [scalarTransform,complexShift]

theorem scalarTransform_add_one {f : ℝ → ℂ} (hf : MemLp f 2 standardG) (z : ℂ) :
    scalarTransform (fun x => 1+f x) z = 1 + scalarTransform f z := by
  have hi : Integrable (fun x => f x*complexShift z x) standardG :=
    hf.integrable_mul (complexShift_lp _)
  have hm : (∫ x, complexShift z x ∂standardG) = 1 := by
    simpa only [scalarTransform,one_mul] using scalarTransform_one z
  simp only [scalarTransform,add_mul,one_mul]
  rw [integral_add ((complexShift_lp _).integrable (by norm_num)) hi,hm]

def tensorWithGaussian (ι : Type) (f : ℝ → ℂ) : Option ι → ℝ → ℂ
  | none => fun _ => 1
  | some _ => f

theorem tensorWithGaussian_lp (ι : Type) {f : ℝ → ℂ} (hf : MemLp f 2 standardG)
    (i : Option ι) : MemLp (tensorWithGaussian ι f i) 2 standardG := by
  cases i with
  | none => exact memLp_const _
  | some i => exact hf

def projectedProduct {B : κ → Option ι → ℝ} (ho : OrthoRows B)
    {f : ℝ → ℂ} (hf : MemLp f 2 standardG) :=
  complexProject ho (productVector (tensorWithGaussian_lp ι hf))

theorem projectedProduct_event {B : κ → Option ι → ℝ} (ho : OrthoRows B)
    {f : ℝ → ℂ} (hf : MemLp f 2 standardG)
    {s : Set (κ → ℝ)} (hs : MeasurableSet s) :
    (∫ z in s, projectedProduct ho hf z ∂gaussianRows κ) =
      ∫ r in projectRows B ⁻¹' s, ∏ i, f (r.1 i) ∂signInput ι 0 := by
  let g := productVector (tensorWithGaussian_lp ι hf)
  have hp := appendReal_preserving ι
  rw [projectedProduct,complexProject_integral ho _ hs]
  have h := setIntegral_map (μ := signInput ι 0) ((observeRows_meas B) hs)
    (Lp.stronglyMeasurable g).aestronglyMeasurable hp.aemeasurable
  rw [hp.map_eq] at h
  refine h.trans (integral_congr_ae ?_)
  apply ae_restrict_of_ae
  have he := hp.quasiMeasurePreserving.ae
    (gaussian_complex_product_lp (tensorWithGaussian_lp ι hf)).coeFn_toLp
  filter_upwards [he] with r hr
  refine hr.trans ?_
  simp only [Fintype.prod_option,tensorWithGaussian,appendReal,one_mul]

/-- Equality in (capBL), with the Gaussian input column included and
    without excluding any rank or zero columns. -/
theorem cap_fock_identity {B : κ → Option ι → ℝ} (ho : OrthoRows B)
    {f : ℝ → ℂ} (hf : MemLp f 2 standardG) :
    (∫ z, ‖projectedProduct ho hf z‖^2 ∂gaussianRows κ) =
      ∫ z, ∏ i, ‖scalarTransform f (complexColumn B z (some i))‖^2 ∂complexRows κ := by
  rw [complexLp_energy,projectedProduct,fock_product_projection]
  simp only [Fintype.prod_option,tensorWithGaussian,scalarTransform_one,norm_one,one_pow,one_mul]

end
end V8.RealModel
