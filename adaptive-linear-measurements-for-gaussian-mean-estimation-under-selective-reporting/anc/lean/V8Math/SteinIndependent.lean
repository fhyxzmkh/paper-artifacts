import V8Math.SteinSummation
import V8Math.FixedProjection

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I] {P : Measure ℝ} [IsProbabilityMeasure P] {f : ℝ → ℝ}

theorem transformed_row (mf : Measurable f) (hf : MemLp f 2 P)
    (hz : (∫ x, f x ∂P) = 0) (w : I → ℝ) (a : ℝ) :
    (∫ y, (rowRead w (f ∘ y)-a)^2 ∂repetitions I P) =
      (∑ i, w i^2)*(∫ x, f x^2 ∂P) + a^2 := by
  let _ := (Measure.isProbabilityMeasure_map_iff mf.aemeasurable (μ := P)).mpr inferInstance
  have hl : MemLp (fun x => x) 2 (P.map f) :=
    (memLp_map_measure_iff measurable_id'.aestronglyMeasurable mf.aemeasurable).mpr hf
  have he : (∫ x, x ∂P.map f) = 0 := by
    rw [integral_map mf.aemeasurable measurable_id'.aestronglyMeasurable,hz]
  have hm := coord_map mf P I
  rw [repetitions,← preserved_integral hm (((rowRead_meas w).sub_const a).pow_const 2),
    mean_sq_center (rowRead_lp hl w),rowRead_second hl he,rowRead_expectation hl,he,
    integral_map mf.aemeasurable (f := fun x => x^2) (by fun_prop),mul_zero,mul_zero,sub_zero]

theorem probe_square (mf : Measurable f) (hf : MemLp f 2 P)
    {m : ℝ} (hz : (∫ x, f x ∂P) = m) (w : I → ℝ) :
    (∫ y, rowRead w (f ∘ y)^2 ∂repetitions I P) ≤
      (∑ i, w i^2)*(∫ x, f x^2 ∂P) + ((∑ i, w i)*m)^2 := by
  let g := fun x => f x-m
  have mg : Measurable g := mf.sub_const _
  have hg : MemLp g 2 P := hf.sub (memLp_const _)
  have h₁ : (∫ x, g x ∂P) = 0 := by
    rw [show g = (fun x => f x-m) from rfl,integral_sub (hf.integrable (by norm_num))
      (integrable_const _),hz,integral_const,probReal_univ,one_smul,sub_self]
  have h₂ : (∫ x, g x^2 ∂P) ≤ ∫ x, f x^2 ∂P := by
    unfold g
    rw [mean_sq_center hf,hz]
    nlinarith
  have he (y : I → ℝ) : rowRead w (f ∘ y) = rowRead w (g ∘ y) - (-((∑ i, w i)*m)) := by
    simp only [rowRead,Function.comp_apply,g,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
    ring
  simp_rw [he]
  rw [transformed_row mg hg h₁,neg_sq]
  exact add_le_add (mul_le_mul_of_nonneg_left h₂ (Finset.sum_nonneg fun _ _ => sq_nonneg _)) le_rfl

end
end V8.RealModel
