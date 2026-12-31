import V8Math.HalfRay

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def rayAverage (b : Bool) (a : ℝ) (f : ℝ → ℝ) (y : ℝ) :=
  ∫ x in raySide b y, f x*rayKernel a y x

variable {a : ℝ} {f : ℝ → ℝ}

theorem rayAverage_nn (b : Bool) (a : ℝ) (hf : ∀ x, 0 ≤ f x) (y : ℝ) :
    0 ≤ rayAverage b a f y :=
  integral_nonneg (fun x => mul_nonneg (hf x) (exp_pos _).le)

theorem rayAverage_int (b : Bool) (ha : 0 < a) (mf : Measurable f) (hi : Integrable f)
    (hf : ∀ x, 0 ≤ f x) :
    Integrable (rayAverage b a f) ∧ (∫ y, rayAverage b a f y) = (∫ x, f x)/a := by
  let F (z : ℝ × ℝ) := f z.2 * halfRay b a z
  have hm : Measurable F := (mf.comp measurable_snd).mul (halfRay_meas _ _)
  have hn (z : ℝ × ℝ) : 0 ≤ F z := mul_nonneg (hf _) (halfRay_nonneg _ _ _)
  have he (x : ℝ) : (∫ y, F (y,x)) = f x/a := by
    change (∫ y, f x * halfRay b a (y,x)) = _
    rw [integral_const_mul,(halfRay_column ha b x).2,mul_one_div]
  have ht : Integrable F (volume.prod volume) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun x => (halfRay_column ha b x).1.const_mul (f x)),?_⟩
    simp_rw [fun z => Real.norm_of_nonneg (hn z),he]
    exact hi.div_const _
  have hr : rayAverage b a f = fun y => ∫ x, F (y,x) := by
    funext y
    rw [rayAverage,← integral_indicator (side_meas b y)]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    by_cases hx : x ∈ raySide b y <;> simp [F,halfRay,hx]
  rw [hr]
  refine ⟨ht.integral_prod_left,?_⟩
  rw [← integral_prod _ ht,integral_prod_symm _ ht]
  simp_rw [he]
  rw [integral_div]

end
end V8.RealModel
