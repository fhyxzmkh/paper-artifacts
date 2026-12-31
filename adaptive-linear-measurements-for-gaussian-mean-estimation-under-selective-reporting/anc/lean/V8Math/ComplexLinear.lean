import V8Math.ComplexProjection

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] {f : ℝ → ℂ}

def smoothC (a b : ℝ) (f : ℝ → ℂ) (z : ℝ) := ∫ h, f (a*z+b*h) ∂standardG

theorem smoothC_energy {a b : ℝ} (hab : a^2+b^2=1) (hf : MemLp f 2 standardG) :
    (∫ z, ‖smoothC a b f z‖^2 ∂standardG) =
      (∫ z, (gaussianAverage a b (fun y => RCLike.re (f y)) z)^2 ∂standardG) +
      ∫ z, (gaussianAverage a b (fun y => RCLike.im (f y)) z)^2 ∂standardG := by
  have hr := (gaussianAverage_lp hab hf.re).integrable_sq
  have hi := (gaussianAverage_lp hab hf.im).integrable_sq
  rw [← integral_add hr hi]
  apply integral_congr_ae
  have h := (hf.comp_measurePreserving (planeMix_preserving hab)).integrable (by norm_num)
  filter_upwards [h.prod_right_ae] with z hz
  change Integrable (fun y => f (a*z+b*y)) standardG at hz
  have h1 := integral_re hz
  have h2 := integral_im hz
  rw [gaussianAverage,gaussianAverage,h1,h2]
  exact complex_pair_norm _ _

theorem coeff_pair_zero {n : ℕ} {hf : MemLp f 2 standardG} (h : seriesCoeffC hf n = 0) :
    normalCoeff hf.re n = 0 ∧ normalCoeff hf.im n = 0 :=
  ⟨congrArg Complex.re h,congrArg Complex.im h⟩

theorem cap_linear {B : κ → Option ι → ℝ} (ho : OrthoRows B)
    (hl : ∀ i, leverage B (some i) ≤ 1/2) (hf : MemLp f 2 standardG)
    (h0 : seriesCoeffC hf 0 = 0) (h1 : seriesCoeffC hf 1 = 0) :
    HasSum (fun n => ‖seriesCoeffC hf (n+2)‖^2 * reportPower B (n+2))
      (∫ z, ‖reportProjectionC ho hf z‖^2 ∂gaussianRows κ) ∧
    (∫ z, ‖reportProjectionC ho hf z‖^2 ∂gaussianRows κ) ≤
      4*reportTrace B * ∫ z, ‖smoothC halfNoise halfNoise f z‖^2 ∂standardG := by
  obtain ⟨r0,i0⟩ := coeff_pair_zero h0
  obtain ⟨r1,i1⟩ := coeff_pair_zero h1
  rw [normalCoeff_zero] at r0 i0
  rw [normalCoeff_one] at r1 i1
  rw [reportProjectionC_energy]
  constructor
  · apply ((reportProjection_series_tail ho hf.re r0 r1).add
      (reportProjection_series_tail ho hf.im i0 i1)).congr_fun
    intro n
    rw [seriesCoeffC,complex_pair_norm]
    ring
  · rw [smoothC_energy halfNoise_rotation hf,mul_add]
    exact add_le_add (cap_linear_bound ho hl hf.re r0 r1) (cap_linear_bound ho hl hf.im i0 i1)

end
end V8.RealModel
