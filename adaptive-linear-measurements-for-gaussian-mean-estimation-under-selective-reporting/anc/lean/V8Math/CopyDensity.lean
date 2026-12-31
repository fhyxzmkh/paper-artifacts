import V8Math.CoarseGroup

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : Ω → X} {L : X → ℝ}

def productWeight (n : ℕ) (L : X → ℝ) (x : Fin n → X) := ∏ i, L (x i)

theorem productWeight_meas (n : ℕ) (ml : Measurable L) : Measurable (productWeight n L) := by
  apply Finset.measurable_prod
  intro i _
  exact ml.comp (measurable_pi_apply i)

theorem productWeight_lp (n : ℕ) (ml : Measurable L) (hl : MemLp L 2 Q) :
    MemLp (productWeight n L) 2 (copies Q n) := by
  apply (memLp_two_iff_integrable_sq (productWeight_meas n ml).aestronglyMeasurable).mpr
  simp only [productWeight,← Finset.prod_pow]
  exact Integrable.fintype_prod (f := fun _ x => L x^2) (μ := fun _ : Fin n => Q)
    fun _ => hl.integrable_sq

theorem productWeight_mean (n : ℕ) (Q : Measure X) [IsProbabilityMeasure Q] (L : X → ℝ) :
    (∫ x, productWeight n L x ∂copies Q n) = (∫ x, L x ∂Q)^n := by
  unfold productWeight
  rw [integral_fintype_prod_eq_prod (fun _ : Fin n => L)]
  simp

theorem ProjectedDensity.power (hf : ProjectedDensity f P Q L) (mf : Measurable f) (n : ℕ) :
    ProjectedDensity (fun x i => f (x i)) (copies P n) (copies Q n) (productWeight n L) := by
  have hn (x : Fin n → X) : 0 ≤ productWeight n L x :=
    Finset.prod_nonneg fun _ _ => hf.2.1 _
  refine ⟨productWeight_meas n hf.1,hn,?_⟩
  have hl : Integrable L Q := by
    apply Integrable.of_integral_ne_zero
    have ht := hf.expect mf (measurable_const (a := (1:ℝ)))
    simp only [integral_const,probReal_univ,one_smul,one_mul] at ht
    rw [← ht];norm_num
  have hi : Integrable (productWeight n L) (copies Q n) :=
    Integrable.fintype_prod (f := fun _ x => L x) (μ := fun _ : Fin n => Q) fun _ => hl
  let _ : IsProbabilityMeasure (P.map f) := (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr inferInstance
  have hm := measurePreserving_pi (fun _ : Fin n => P) (fun _ => P.map f)
    (f := fun _ => f) (fun _ => ⟨mf,rfl⟩)
  rw [show (copies P n).map (fun x i => f (x i)) = copies (P.map f) n from hm.map_eq]
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hi.restrict (ae_of_all _ hn)]
  have e (i : Fin n) : (P.map f) (s i) = ENNReal.ofReal (∫ x in s i, L x ∂Q) := by
    rw [hf.2.2,withDensity_apply _ (hs i),
      ← ofReal_integral_eq_lintegral_ofReal hl.restrict (ae_of_all _ hf.2.1)]
  simp_rw [e]
  rw [copies,Measure.restrict_pi_pi]
  unfold productWeight
  rw [integral_fintype_prod_eq_prod (fun _ : Fin n => L),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg hf.2.1)]

end
end V8.RealModel
