import V8Math.AdjointView

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem reportProjection_series {B : κ → Option ι → ℝ} (ho : OrthoRows B)
    {f : ℝ → ℝ} (hf : MemLp f 2 standardG) :
    HasSum (fun n => reportPower B n * normalCoeff hf n ^ 2)
      (‖reportProjection ho (hf.toLp f)‖^2) := by
  let p := fun i => coordinateProjection ho (some i) (hf.toLp f)
  have h (i j : ι) : HasSum
      (fun n => gramEntry B (some i) (some j) ^ n * normalCoeff hf n ^2)
      (inner ℝ (p i) (p j)) := by
    apply (coordinateProjection_series ho (some i) (some j) hf hf).congr_fun
    intro n
    ring
  have h1 (i : ι) : HasSum (fun n => ∑ j, gramEntry B (some i) (some j)^n * normalCoeff hf n^2)
      (∑ j, inner ℝ (p i) (p j)) := hasSum_sum (fun j _ => h i j)
  have h2 := hasSum_sum (s := Finset.univ) (fun i _ => h1 i)
  rw [← real_inner_self_eq_norm_sq,reportProjection,sum_inner]
  simp_rw [inner_sum,reportPower,Finset.sum_mul]
  exact h2

theorem reportProjection_series_tail {B : κ → Option ι → ℝ} (ho : OrthoRows B)
    {f : ℝ → ℝ} (hf : MemLp f 2 standardG)
    (h₀ : (∫ y, f y ∂standardG) = 0) (h₁ : (∫ y, y*f y ∂standardG) = 0) :
    HasSum (fun n => reportPower B (n+2) * normalCoeff hf (n+2)^2)
      (‖reportProjection ho (hf.toLp f)‖^2) := by
  have h := (hasSum_nat_add_iff' 2).mpr (reportProjection_series ho hf)
  have h0 := (normalCoeff_zero hf).trans h₀
  have h1 := (normalCoeff_one hf).trans h₁
  simpa only [Finset.sum_range_succ,Finset.sum_range_zero,h0,h1,zero_pow (by decide : 2 ≠ 0),
    mul_zero,zero_add,sub_zero] using h

/-- Equation (caplinear). The left side is the projection of the sum of
    input functions, as witnessed by reportProjection_integral. -/
theorem cap_linear_bound {B : κ → Option ι → ℝ} (ho : OrthoRows B)
    (hl : ∀ i, leverage B (some i) ≤ 1/2) {f : ℝ → ℝ} (hf : MemLp f 2 standardG)
    (h₀ : (∫ y, f y ∂standardG) = 0) (h₁ : (∫ y, y*f y ∂standardG) = 0) :
    ‖reportProjection ho (hf.toLp f)‖^2 ≤
      4*reportTrace B * ∫ y, gaussianAverage (√(1/2)) (√(1/2)) f y ^2 ∂standardG := by
  have he : (√((1:ℝ)/2))^2 = (1:ℝ)/2 := Real.sq_sqrt (by norm_num)
  have h := gaussianAverage_parseval
    (show (√((1:ℝ)/2))^2 + (√((1:ℝ)/2))^2 = 1 by rw [he]; norm_num) hf
  rw [he] at h
  apply hasSum_le _ (reportProjection_series ho hf) (h.mul_left (4*reportTrace B))
  intro n
  by_cases hn : 2 ≤ n
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (reportPower_bound ho hl hn) (sq_nonneg _)
  · have h0 := (normalCoeff_zero hf).trans h₀
    have h1 := (normalCoeff_one hf).trans h₁
    rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl
    · simp [h0]
    · simp [h1]

end
end V8.RealModel
