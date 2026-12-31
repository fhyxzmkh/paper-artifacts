import V8Math.MomentOrder

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def smoothVector {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (v : LineL2) : LineL2 :=
  let h : (√x)^2 + (√(1-x))^2 = 1 := by
    rw [Real.sq_sqrt hx.1,Real.sq_sqrt (sub_nonneg.mpr hx.2)]
    ring
  (gaussianAverage_lp h (Lp.memLp v)).toLp _

theorem tilt_inner_integral (t : ℝ) (v : LineL2) :
    inner ℝ (tiltVector t) v = gaussianTransform v t := by
  rw [L2.inner_def,gaussianTransform]
  apply integral_congr_ae
  filter_upwards [(shiftLikelihood_lp t).coeFn_toLp] with y hy
  simp only [tiltVector,RCLike.inner_apply,conj_trivial,hy]

theorem smoothVector_transform {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (v : LineL2) (t : ℝ) :
    inner ℝ (tiltVector t) (smoothVector hx v) = inner ℝ (tiltVector (√x*t)) v := by
  have h : (√x)^2 + (√(1-x))^2 = 1 := by
    rw [Real.sq_sqrt hx.1,Real.sq_sqrt (sub_nonneg.mpr hx.2)]
    ring
  rw [tilt_inner_integral,tilt_inner_integral,gaussianTransform,gaussianTransform,
    ← gaussianAverage_transform h (Lp.memLp v)]
  apply integral_congr_ae
  filter_upwards [(gaussianAverage_lp h (Lp.memLp v)).coeFn_toLp] with y hy
  exact congrArg (fun q => q * shiftLikelihood t y) hy

theorem smoothVector_coeff {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (v : LineL2) (n : ℕ) :
    gaussianSeries (smoothVector hx v) n = (√x)^n * gaussianSeries v n := by
  have h : (√x)^2 + (√(1-x))^2 = 1 := by
    rw [Real.sq_sqrt hx.1,Real.sq_sqrt (sub_nonneg.mpr hx.2)]
    ring
  have he : (Lp.memLp v).toLp _ = v := Lp.ext (Lp.memLp v).coeFn_toLp
  have ha := congrFun (gaussianAverage_coeff h (Lp.memLp v)) n
  unfold normalCoeff at ha
  simp only [he] at ha
  exact ha

theorem smoothVector_bound {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) {v : LineL2}
    {k : ℕ} (h : ∀ n < k, gaussianSeries v n = 0) :
    ‖smoothVector hx v‖ ≤ (√x)^k * ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ (√x)^k * ‖v‖)).mp
  rw [mul_pow]
  apply hasSum_le _ (gaussianSeries_energy _) ((gaussianSeries_energy v).mul_left _)
  intro n
  rw [smoothVector_coeff,mul_pow]
  by_cases hn : n < k
  · simp [h n hn]
  · have hr := Real.sqrt_le_iff.mpr (show 0 ≤ (1:ℝ) ∧ x ≤ 1^2 from ⟨by norm_num, by simpa using hx.2⟩)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity)
        (pow_le_pow_of_le_one (Real.sqrt_nonneg _) hr (le_of_not_gt hn)) _) (sq_nonneg _)

end
end V8.RealModel
