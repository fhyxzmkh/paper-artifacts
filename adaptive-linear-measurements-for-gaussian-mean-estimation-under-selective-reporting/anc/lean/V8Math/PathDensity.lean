import V8Math.PathProduct

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I] {P : Measure ℝ} [IsProbabilityMeasure P] {p : ℝ → ℝ}

def iidPDF (I : Type) [Fintype I] (p : ℝ → ℝ) (x : I → ℝ) := ∏ i, p (x i)

theorem density_norm (hp : ProjectedDensity id P volume p) : (∫ x, p x) = 1 := by
  have h := hp.expect measurable_id (measurable_const (a := (1:ℝ)))
  simpa using h.symm

theorem iid_volume_density (I : Type) [Fintype I] (hp : ProjectedDensity id P volume p) :
    ProjectedDensity id (repetitions I P) volume (iidPDF I p) := by
  have hm : Measurable (iidPDF I p) :=
    Finset.measurable_prod _ fun i _ => hp.1.comp (measurable_pi_apply i)
  have hn (x : I → ℝ) : 0 ≤ iidPDF I p x := Finset.prod_nonneg fun _ _ => hp.2.1 _
  refine ⟨hm,hn,?_⟩
  have hi : Integrable p := Integrable.of_integral_ne_zero (by rw [density_norm hp];norm_num)
  have hj : Integrable (iidPDF I p) :=
    Integrable.fintype_prod (μ := fun _ : I => volume) (f := fun _ => p) (fun _ => hi)
  rw [Measure.map_id,repetitions]
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hj.restrict (ae_of_all _ hn)]
  have he (i : I) : P (s i) = ENNReal.ofReal (∫ x in s i, p x) := by
    have hd := hp.2.2
    rw [Measure.map_id] at hd
    rw [hd,withDensity_apply _ (hs i),
      ← ofReal_integral_eq_lintegral_ofReal hi.restrict (ae_of_all _ hp.2.1)]
  simp_rw [he]
  rw [volume_pi,Measure.restrict_pi_pi]
  unfold iidPDF
  rw [integral_fintype_prod_eq_prod (fun _ : I => p),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg hp.2.1)]

theorem iid_expect (hp : ProjectedDensity id P volume p) {f : (I → ℝ) → ℝ} (mf : Measurable f) :
    (∫ x, f x ∂repetitions I P) = ∫ x, f x * iidPDF I p x :=
  (iid_volume_density I hp).expect measurable_id mf

end
end V8.RealModel
