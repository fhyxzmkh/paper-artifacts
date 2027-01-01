import ProjectionLaw
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace Dropout
set_option maxHeartbeats 2100000
variable {K : ℝ} {F : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem sumEnergy_nonneg (a : Ordinary K) (n : ℕ) : 0 ≤ sumEnergy a n := by
  apply sum_nonneg
  intro j _
  apply sum_nonneg
  intro r hr
  exact mul_nonneg ((atScale a j).hp r hr) (sq_nonneg _)

/-- This envelope is used only for integrability at each finite F. -/
theorem sumEnergy_envelope (a : Ordinary K) (n : ℕ) :
    sumEnergy a n ≤ ∑ j ∈ range n, K^2*(K^2*4^j) := by
  apply sum_le_sum
  intro j _
  apply (mass_coarse (atScale a j)).trans
  rw [window_scale_square]
  have hk : 0 < (a.k:ℝ) := by linarith [a.hk]
  have he : K^2 / (margin a ^ 2 / 4^j) = K^2*((a.k:ℝ)^2*4^j) := by
    unfold margin
    field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by nlinarith [a.hK]) (by positivity)) (sq_nonneg _)

/-- Only the discrete cell pattern enters the projection. A continuous
    location or public design may be part of Ω. -/
structure PatternLaw (μ : Measure Ω) (K : ℝ) (F : ℕ) where
  a : Ω → Ordinary K
  meas : ∀ s : Set (Ordinary K), MeasurableSet (a ⁻¹' s)
  hk : 0 < K
  hf : 0 < F
  im : Integrable (fun x => ((a x).xs.length:ℝ)) μ
  first : (∫ x, ((a x).xs.length:ℝ) ∂μ) ≤ 2*K

variable (w : PatternLaw μ K F)

theorem pattern_measurable {β : Type*} [MeasurableSpace β] (g : Ordinary K → β) :
    Measurable (fun x => g (w.a x)) := fun s _ => w.meas (g ⁻¹' s)

theorem sumEnergy_integrable [IsProbabilityMeasure μ] :
    Integrable (fun x => sumEnergy (w.a x) F) μ := by
  apply (integrable_const (μ:=μ) (∑ j ∈ range F, K^2*(K^2*4^j))).mono'
    (pattern_measurable w (fun a => sumEnergy a F)).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sumEnergy_nonneg _ _)]
  exact sumEnergy_envelope _ _

def patternBatch [IsProbabilityMeasure μ] : WindowBatch μ K (K^2) K F where
  k := fun x => (w.a x).k
  δ := fun x => margin (w.a x)
  m := fun x => (w.a x).xs.length
  step := fun x => scaleAt (w.a x)
  slice := fun x => atScale (w.a x)
  hK := w.hk
  hC := sq_nonneg _
  hF := w.hf
  hk := fun x => ⟨by linarith [(w.a x).hk],(w.a x).hK⟩
  hd := fun x => ⟨(margin_bounds _).1,by linarith [(margin_bounds (w.a x)).2]⟩
  ht := fun x j => (scale_valid (w.a x) j).1
  dyadic := fun x => window_scale_square (w.a x)
  sameCount := fun _ _ => rfl
  im := w.im
  first := w.first
  ir := sumEnergy_integrable w

def patternKernel : Kernel Ω Readout where
  toFun x := readoutLaw (w.a x) F
  measurable' := pattern_measurable w (fun a => readoutLaw a F)

theorem pattern_markov : IsMarkovKernel (patternKernel w) :=
  ⟨fun x => readout_probability (w.a x) w.hf⟩

def projectionLaw := μ ⊗ₘ patternKernel w

def actualZ (z : Ω × Readout) := readoutZ (w.a z.1) F z.2

theorem projection_probability [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (projectionLaw w) := by
  let _ := pattern_markov w
  unfold projectionLaw
  infer_instance

theorem projection_measurable : Measurable (actualZ w) :=
  measurable_from_prod_countable_left (fun y => pattern_measurable w (fun a => readoutZ a F y))

theorem projection_integrable [IsProbabilityMeasure μ] :
    Integrable (fun z => actualZ w z ^ 2) (projectionLaw w) := by
  let _ := pattern_markov w
  apply (Measure.integrable_compProd_iff
    ((projection_measurable w).pow_const 2).aestronglyMeasurable).2
  refine ⟨Filter.Eventually.of_forall (fun x => readout_integrable (w.a x) F _),?_⟩
  change Integrable (fun x => ∫ y, ‖readoutZ (w.a x) F y ^ 2‖ ∂readoutLaw (w.a x) F) μ
  simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (_:ℝ)),readout_square]
  exact ((sumEnergy_integrable w).div_const _).div_const _

theorem projection_identity [IsProbabilityMeasure μ] :
    (∫ z, actualZ w z ^ 2 ∂projectionLaw w) =
      ((∫ x, ∑ j ∈ range F, residualMass ((patternBatch w).slice x j) ∂μ)/F)/2 := by
  let _ := pattern_markov w
  unfold projectionLaw
  rw [Measure.integral_compProd (projection_integrable w)]
  change (∫ x, ∫ y, readoutZ (w.a x) F y ^ 2 ∂readoutLaw (w.a x) F ∂μ) = _
  simp_rw [readout_square]
  rw [integral_div,integral_div]
  rfl

theorem ordinary_energy [IsProbabilityMeasure μ] :
    Energy (projectionLaw w) (actualZ w) (residualBudget K (K^2) K F / 2) :=
  projected_energy _ _ (patternBatch w) (projection_integrable w) (projection_identity w)

end Dropout

#print axioms Dropout.sumEnergy_nonneg
#print axioms Dropout.sumEnergy_envelope
#print axioms Dropout.pattern_measurable
#print axioms Dropout.sumEnergy_integrable
#print axioms Dropout.pattern_markov
#print axioms Dropout.projection_probability
#print axioms Dropout.projection_measurable
#print axioms Dropout.projection_integrable
#print axioms Dropout.projection_identity
#print axioms Dropout.ordinary_energy
