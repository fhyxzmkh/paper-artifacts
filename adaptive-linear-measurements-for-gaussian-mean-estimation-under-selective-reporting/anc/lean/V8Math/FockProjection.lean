import V8Math.ComplexColumn

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open ContinuousLinearMap
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem complexProject_integral {B : κ → ι → ℝ} (ho : OrthoRows B) (f : ComplexL2 ι)
    {s : Set (κ → ℝ)} (hs : MeasurableSet s) :
    (∫ z in s, complexProject ho f z ∂gaussianRows κ) =
      ∫ y in observeRows B ⁻¹' s, f y ∂gaussianRows ι := by
  let d := s.indicator (fun _ => (1:ℂ))
  have hd : MemLp d 2 (gaussianRows κ) := (memLp_const (1:ℂ)).indicator hs.nullMeasurableSet
  have h := adjoint_inner_right (complexPull ho) (hd.toLp d) f
  rw [L2.inner_def,L2.inner_def] at h
  have hm := gaussianRows_preserving ho
  have hp : (fun x => complexPull ho (hd.toLp d) x) =ᵐ[gaussianRows ι]
      fun x => d (observeRows B x) :=
    (Lp.coeFn_compMeasurePreserving _ hm).trans (hm.quasiMeasurePreserving.ae hd.coeFn_toLp)
  rw [← integral_indicator hs,← integral_indicator (hm.measurable hs)]
  refine Eq.trans (integral_congr_ae ?_) (h.trans (integral_congr_ae ?_))
  · filter_upwards [hd.coeFn_toLp] with z hz
    by_cases hzs : z ∈ s <;> simp [complexProject,RCLike.inner_apply,hz,d,Set.indicator,hzs]
  · filter_upwards [hp] with y hy
    by_cases hys : observeRows B y ∈ s <;> simp [RCLike.inner_apply,hy,d,Set.indicator,hys]

def scalarTransform (f : ℝ → ℂ) (z : ℂ) := ∫ x, f x * complexShift z x ∂standardG

def productVector {f : ι → ℝ → ℂ} (hf : ∀ i, MemLp (f i) 2 standardG) : ComplexL2 ι :=
  (gaussian_complex_product_lp hf).toLp _

theorem fock_product_value {B : κ → ι → ℝ} (ho : OrthoRows B)
    {f : ι → ℝ → ℂ} (hf : ∀ i, MemLp (f i) 2 standardG) (z : κ → ℂ) :
    fockEvaluation (complexProject ho (productVector hf)) z =
      ∏ i, scalarTransform (f i) (complexColumn B z i) := by
  rw [fockEvaluation_project]
  have hp : MemLp (fun y => ∏ i, f i (y i)) 2 (gaussianRows ι) := gaussian_complex_product_lp hf
  refine (fockEvaluation_function hp (complexColumn B z)).trans ?_
  simp only [shiftProduct,← Finset.prod_mul_distrib,scalarTransform,gaussianRows]
  exact integral_fintype_prod_eq_prod (fun i x => f i x * complexShift (complexColumn B z i) x)

theorem fock_product_projection {B : κ → ι → ℝ} (ho : OrthoRows B)
    {f : ι → ℝ → ℂ} (hf : ∀ i, MemLp (f i) 2 standardG) :
    ‖complexProject ho (productVector hf)‖^2 =
      ∫ z, ∏ i, ‖scalarTransform (f i) (complexColumn B z i)‖^2 ∂complexRows κ := by
  rw [← fockEvaluation_norm]
  simp_rw [fock_product_value ho hf,norm_prod,Finset.prod_pow]

end
end V8.RealModel
