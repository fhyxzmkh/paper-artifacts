import V8Math.CenterTests

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {J Y : Type} [Fintype J] [MeasurableSpace Y]

def vectorPay (a z : J → ℝ) := ∑ j, dualPay (z j) (a j)

theorem vectorPay_gauss (a : J → ℝ) :
    (∫ z, Real.exp (vectorPay a z) ∂gaussianRows J) = 1 := by
  simp only [vectorPay,Real.exp_sum]
  rw [gaussianRows,integral_fintype_prod_eq_prod (fun i x => Real.exp (dualPay x (a i)))]
  simp only [dualPay,fun j => (standardG_tilt (a j)).2,Finset.prod_const_one]

theorem vectorPay_exp_int (a : J → ℝ) :
    Integrable (fun z => Real.exp (vectorPay a z)) (gaussianRows J) := by
  by_contra h
  have h1 := vectorPay_gauss a
  rw [integral_undef h] at h1
  norm_num at h1

def jointPay (s : ℝ) (g : Y → ℝ) (a : J → Y → ℝ) (p : Y × (J → ℝ)) :=
  dualPay s (g p.1)+vectorPay (fun i => a i p.1) p.2

variable {g : Y → ℝ} {a : J → Y → ℝ}

theorem jointPay_meas (mg : Measurable g) (ma : ∀ i, Measurable (a i)) (s : ℝ) :
    Measurable (jointPay s g a) := by
  unfold jointPay vectorPay dualPay
  fun_prop

omit [MeasurableSpace Y] in
theorem jointPay_fiber (g : Y → ℝ) (a : J → Y → ℝ) (s : ℝ) (y : Y) :
    (∫ z, Real.exp (jointPay s g a (y,z)) ∂gaussianRows J) = Real.exp (dualPay s (g y)) := by
  simp only [jointPay,Real.exp_add]
  rw [integral_const_mul,vectorPay_gauss,mul_one]

theorem jointPay_gauss (mg : Measurable g) (ma : ∀ i, Measurable (a i))
    (s : ℝ) (R : Measure Y) [IsProbabilityMeasure R] :
    Integrable (fun z => Real.exp (jointPay s g a z)) (R.prod (gaussianRows J)) ∧
    (∫ z, Real.exp (jointPay s g a z) ∂R.prod (gaussianRows J)) =
      ∫ y, Real.exp (dualPay s (g y)) ∂R := by
  have hi : Integrable (fun z => Real.exp (jointPay s g a z)) (R.prod (gaussianRows J)) := by
    apply (integrable_prod_iff (jointPay_meas mg ma s).exp.aestronglyMeasurable).mpr
    constructor
    · filter_upwards with y
      simp only [jointPay,Real.exp_add]
      exact (vectorPay_exp_int _).const_mul _
    · simp only [Real.norm_of_nonneg (Real.exp_pos _).le,jointPay_fiber]
      exact dualPay_exp mg _
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  simp_rw [jointPay_fiber]

end
end V8.RealModel
