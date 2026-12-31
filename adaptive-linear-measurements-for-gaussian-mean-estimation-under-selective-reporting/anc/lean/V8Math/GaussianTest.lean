import V8Math.EqualSites

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def eventProb (x : ℝ) (E : Set ℝ) := (gaussianReal x 1).real E
def shiftRatio (x y z : ℝ) := Real.exp ((y-x)*(z-(x+y)/2))

theorem eventProb_mem (x : ℝ) (E : Set ℝ) : eventProb x E ∈ Icc (0:ℝ) 1 :=
  ⟨measureReal_nonneg,(measureReal_mono (subset_univ E) (μ := gaussianReal x 1)).trans_eq
    probReal_univ⟩

theorem eventProb_compl (x : ℝ) {E : Set ℝ} (he : MeasurableSet E) :
    eventProb x Eᶜ = 1-eventProb x E := by
  rw [eventProb,eventProb,measureReal_compl he,probReal_univ]

theorem eventProb_tail (x t : ℝ) : eventProb x (Ioi t) = Q (t-x) := real_tail x t

theorem eventProb_density (x : ℝ) {E : Set ℝ} (he : MeasurableSet E) :
    eventProb x E = ∫ z, E.indicator (gaussianPDFReal x 1) z := by
  rw [eventProb,Measure.real_def,gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (fun _ => gaussianPDFReal_nonneg _ _ _)),
    integral_indicator he]

theorem shift_ratio (x y z : ℝ) :
    gaussianPDFReal y 1 z = shiftRatio x y z * gaussianPDFReal x 1 z := by
  simp only [shiftRatio,gaussianPDFReal_def,NNReal.coe_one,mul_one]
  rw [mul_left_comm,← Real.exp_add]
  congr 2
  ring

theorem shift_ratio_mono {x y : ℝ} (hxy : x ≤ y) : Monotone (shiftRatio x y) := by
  intro z w h
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub h le_rfl) (sub_nonneg.mpr hxy))

def testKernel (x y t z : ℝ) :=
  gaussianPDFReal y 1 z - shiftRatio x y t * gaussianPDFReal x 1 z

theorem kernel_int (x y t : ℝ) : Integrable (testKernel x y t) :=
  (integrable_gaussianPDFReal _ _).sub ((integrable_gaussianPDFReal _ _).const_mul _)

theorem kernel_sign {x y : ℝ} (hxy : x ≤ y) (t z : ℝ) :
    (t ≤ z → 0 ≤ testKernel x y t z) ∧ (z ≤ t → testKernel x y t z ≤ 0) := by
  rw [testKernel,shift_ratio x y]
  exact ⟨fun h => sub_nonneg.mpr (mul_le_mul_of_nonneg_right (shift_ratio_mono hxy h)
    (gaussianPDFReal_nonneg _ _ _)),fun h => sub_nonpos.mpr (mul_le_mul_of_nonneg_right
      (shift_ratio_mono hxy h) (gaussianPDFReal_nonneg _ _ _))⟩

theorem kernel_event (x y t : ℝ) {E : Set ℝ} (he : MeasurableSet E) :
    eventProb y E-shiftRatio x y t*eventProb x E = ∫ z in E, testKernel x y t z := by
  unfold testKernel
  rw [eventProb_density _ he,eventProb_density _ he,integral_indicator he,
    integral_indicator he,integral_sub (integrable_gaussianPDFReal _ _).integrableOn
      ((integrable_gaussianPDFReal _ _).integrableOn.const_mul _),integral_const_mul]

theorem gaussian_test {x y : ℝ} (hxy : x ≤ y) (t : ℝ) {E : Set ℝ} (he : MeasurableSet E) :
    eventProb y E-shiftRatio x y t*eventProb x E ≤ Q (t-y)-shiftRatio x y t*Q (t-x) := by
  rw [← eventProb_tail y t,← eventProb_tail x t,kernel_event _ _ _ he,
    kernel_event _ _ _ measurableSet_Ioi,← integral_indicator he,
    ← integral_indicator measurableSet_Ioi]
  apply integral_mono ((kernel_int ..).indicator he) ((kernel_int ..).indicator measurableSet_Ioi)
  intro z
  obtain ⟨hl,hu⟩ := kernel_sign hxy t z
  by_cases h : t < z
  · by_cases hz : z ∈ E <;> simp [hz,h,hl h.le]
  · by_cases hz : z ∈ E <;> simp [hz,h,hu (le_of_not_gt h)]

end
end V8.RealModel
