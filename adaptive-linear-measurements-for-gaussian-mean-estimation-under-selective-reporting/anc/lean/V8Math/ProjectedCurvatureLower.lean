import V8Math.ProjectedKernel
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.L2Space

open Real MeasureTheory Set
open scoped Real
set_option autoImplicit false

namespace V8.RealModel
noncomputable section

private theorem projected_curvature_point_lower {θ ψ L y Y : ℝ} (h : -Y ≤ ψ-θ*y) :
    2*exp (-Y-θ*L-3/2*(L+y)^2) ≤ projectedCurvature θ ψ (L+y) := by
  have hd : cosh (L+y)^3 ≤ exp (3/2*(L+y)^2) := calc
    _ ≤ (exp ((L+y)^2/2))^3 :=
      pow_le_pow_left₀ (cosh_pos _).le (cosh_le_exp_half_sq _) _
    _ = _ := by
      rw [← exp_natCast_mul]
      congr 1
      norm_num
      ring
  calc
    _ ≤ 2*exp (ψ-θ*(L+y)-3/2*(L+y)^2) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [h])) (by norm_num)
    _ = 2*exp (ψ-θ*(L+y))/exp (3/2*(L+y)^2) := by rw [exp_sub, mul_div_assoc]
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos (cosh_pos _) _) hd

/-- Jensen's lower curvature bound under the size-biased probability law in F.1. -/
theorem projected_curvature_average_lower {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {θ ψ y Y M Q : ℝ}
    (hθ : |θ| ≤ 1) (hψ : ψ ≤ 0) (hY : -Y ≤ ψ-θ*y) (hx : MemLp X 2 P)
    (hM : |∫ w, X w ∂P| ≤ M) (hQ : (∫ w, (X w+y)^2 ∂P) ≤ Q) :
    2*exp (-Y-M-3/2*Q) ≤ ∫ w, projectedCurvature θ ψ (X w+y) ∂P := by
  let f (w : Ω) := -Y-θ*X w-3/2*(X w+y)^2
  have hxi := hx.integrable (by norm_num : (1:ENNReal) ≤ 2)
  have hquad0 : Integrable (fun w => (X w+y)^2) P := (hx.add (memLp_const y)).integrable_sq
  have hlin : Integrable (fun w => -Y-θ*X w) P := (integrable_const _).sub (hxi.const_mul _)
  have hquad : Integrable (fun w => 3/2*(X w+y)^2) P := hquad0.const_mul _
  have hf : Integrable f P := hlin.sub hquad
  have hb (w : Ω) : 2*exp (f w) ≤ projectedCurvature θ ψ (X w+y) :=
    projected_curvature_point_lower hY
  have he : Integrable (fun w => exp (f w)) P := by
    refine (integrable_const ((64/27:ℝ)/2)).mono' hf.aemeasurable.exp.aestronglyMeasurable ?_
    exact ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      linarith only [hb w, projected_curvature_le hθ hψ (X w+y)]
  have hc : Continuous (projectedCurvature θ ψ) := continuous_iff_continuousAt.mpr
    fun x => (projected_curvature_deriv θ ψ x).continuousAt
  have hm : Integrable (fun w => projectedCurvature θ ψ (X w+y)) P := by
    refine (integrable_const (64/27:ℝ)).mono'
      (hc.measurable.comp_aemeasurable (hx.aemeasurable.add aemeasurable_const)).aestronglyMeasurable ?_
    exact ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_pos (projected_curvature_pos θ ψ _)]
      exact projected_curvature_le hθ hψ _
  have hJ := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun w => mem_univ (f w)) hf he
  have hmean : -Y-M-3/2*Q ≤ ∫ w, f w ∂P := by
    have h₁ : θ*(∫ w, X w ∂P) ≤ M := calc
      _ ≤ |θ*(∫ w, X w ∂P)| := le_abs_self _
      _ = |θ| *|∫ w, X w ∂P| := abs_mul _ _
      _ ≤ 1*|∫ w, X w ∂P| := mul_le_mul_of_nonneg_right hθ (abs_nonneg _)
      _ ≤ M := by simpa only [one_mul] using hM
    unfold f
    rw [integral_sub hlin hquad, integral_sub (integrable_const _) (hxi.const_mul θ)]
    simp only [integral_const, probReal_univ, one_smul, integral_const_mul]
    linarith only [h₁, hQ]
  calc
    _ ≤ 2*exp (∫ w, f w ∂P) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr hmean) (by norm_num)
    _ ≤ 2*(∫ w, exp (f w) ∂P) :=
      mul_le_mul_of_nonneg_left hJ (by norm_num)
    _ ≤ _ := by
      rw [← integral_const_mul]
      exact integral_mono (he.const_mul _) hm hb

end
end V8.RealModel
