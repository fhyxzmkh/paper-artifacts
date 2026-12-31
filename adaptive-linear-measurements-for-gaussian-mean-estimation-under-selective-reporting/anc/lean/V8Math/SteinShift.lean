import V8Math.RampStein

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def rampShift (t d a x : ℝ) := rampPDF t d (x-a)/rampPDF t d x

theorem ramp_shift_density {t : ℝ} (ht : |t| ≤ 0.012) (d a : ℝ) :
    ProjectedDensity (fun x : ℝ => x+a) (millSignal t d) (millSignal t d)
      (rampShift t d a) := by
  have h : ProjectedDensity id (millSignal t d) volume (rampPDF t d) :=
    ⟨(rampPDF_cont _ _).measurable,fun x => (rampPDF_pos ht _ x).le,
      Measure.map_id.trans (mill_signal_pdf ht d)⟩
  have hp : MeasurePreserving (addEquivReal a) volume volume :=
    measurePreserving_add_right volume a
  have he : (millSignal t d).map (fun x => x+a) =
      volume.withDensity (fun x => ENNReal.ofReal (rampPDF t d (x-a))) :=
    (projectedDensity_transfer measurable_id h _ hp).2.2
  have hm : Measurable (rampShift t d a) :=
    (h.1.comp (measurable_id'.sub_const _)).div h.1
  refine ⟨hm,fun x => (div_pos (rampPDF_pos ht _ _) (rampPDF_pos ht _ x)).le,?_⟩
  rw [he,mill_signal_pdf ht,← withDensity_mul _ h.1.ennreal_ofReal hm.ennreal_ofReal]
  apply withDensity_congr_ae
  apply ae_of_all
  intro x
  simp only [Pi.mul_apply,← ENNReal.ofReal_mul (rampPDF_pos ht d x).le,
    rampShift,mul_div_cancel₀ _ (rampPDF_pos ht d x).ne']

theorem ramp_shift_zero {t : ℝ} (ht : |t| ≤ 0.012) (d x : ℝ) :
    rampShift t d 0 x = 1 := by
  rw [rampShift,sub_zero,div_self (rampPDF_pos ht _ _).ne']

theorem projected_independent {I : Type} [Fintype I] {P : I → Measure ℝ}
    [∀ i, IsProbabilityMeasure (P i)] {f L : I → ℝ → ℝ}
    (hf : ∀ i, Measurable (f i)) (h : ∀ i, ProjectedDensity (f i) (P i) (P i) (L i)) :
    ProjectedDensity (fun x i => f i (x i)) (Measure.pi P) (Measure.pi P)
      (fun x => ∏ i, L i (x i)) := by
  have hn (x : I → ℝ) : 0 ≤ ∏ i, L i (x i) :=
    Finset.prod_nonneg fun i _ => (h i).2.1 _
  refine ⟨Finset.measurable_prod _ (fun i _ => (h i).1.comp (measurable_pi_apply i)),hn,?_⟩
  have hl (i : I) : Integrable (L i) (P i) := Integrable.of_integral_ne_zero
    (by rw [(h i).unit_mass (hf i)];norm_num)
  have hi : Integrable (fun x => ∏ i, L i (x i)) (Measure.pi P) := Integrable.fintype_prod hl
  let _ (i : I) : IsProbabilityMeasure ((P i).map (f i)) :=
    (Measure.isProbabilityMeasure_map_iff (hf i).aemeasurable).mpr inferInstance
  rw [Measure.pi_map_pi (X := fun _ : I => ℝ) (Y := fun _ : I => ℝ)
    (μ := P) (f := f) (fun i => (hf i).aemeasurable)]
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hi.restrict (ae_of_all _ hn)]
  have e (i : I) : (P i).map (f i) (s i) = ENNReal.ofReal (∫ x in s i, L i x ∂P i) := by
    rw [(h i).2.2,withDensity_apply _ (hs i),
      ← ofReal_integral_eq_lintegral_ofReal (hl i).restrict (ae_of_all _ (h i).2.1)]
  simp_rw [e]
  rw [Measure.restrict_pi_pi,integral_fintype_prod_eq_prod L,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (h i).2.1)]

end
end V8.RealModel
