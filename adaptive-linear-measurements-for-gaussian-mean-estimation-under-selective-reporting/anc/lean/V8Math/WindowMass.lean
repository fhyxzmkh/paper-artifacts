import V8Math.WindowAverage

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 320000
namespace V8.RealModel
noncomputable section

def windowSet : Set ℝ := Icc (-1/2) (1/2)
def windowProb : ℝ := standardG.real windowSet
def capInfo : ℝ := 2*pairScoreVariance +
  ∫ v in windowSet, pairScoreVariance - capW v ∂standardG

theorem windowSet_meas : MeasurableSet windowSet := measurableSet_Icc

theorem mem_windowSet (v : ℝ) : v ∈ windowSet ↔ |v| ≤ 1/2 := by
  rw [windowSet,mem_Icc,abs_le,neg_div]

theorem capH_cont : Continuous (Function.uncurry capH) := by
  change Continuous (fun p : ℝ × ℝ => capScore 2 ((p.1+p.2)/√2) + capScore 2 ((p.1-p.2)/√2))
  exact ((capScore_continuous _).comp (by fun_prop :
    Continuous (fun p : ℝ × ℝ => (p.1+p.2)/√2))).add
    ((capScore_continuous _).comp (by fun_prop :
      Continuous (fun p : ℝ × ℝ => (p.1-p.2)/√2)))

theorem capH_deviation (v x : ℝ) : |capH v x - capScore 4 v| ≤ 8 := by
  rw [capH_formula,capScore_four,mirroredSign]
  unfold smoothSign
  have h := abs_le.mp (oddGaussianTail_bound (corrArg (v/√3) (sumCorr 3) x))
  have k := abs_le.mp (oddGaussianTail_bound (corrArg (v/√3) (-sumCorr 3) x))
  have l := abs_le.mp (oddGaussianTail_bound (v/√3))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem capW_cont : Continuous capW := by
  apply continuous_of_dominated (μ := standardG) (F := fun v x => (capH v x-capScore 4 v)^2)
    (bound := fun _ => 64)
  · intro v
    have h : Continuous (capH v) := by
      simpa only [Function.comp_def,Function.uncurry_apply_pair] using
        capH_cont.comp (show Continuous (fun x : ℝ => (v,x)) by fun_prop)
    exact ((h.sub (continuous_const (y := capScore 4 v))).pow 2).aestronglyMeasurable
  · intro v
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (capH_deviation v x) 2).trans (by norm_num)
  · exact integrable_const _
  · apply ae_of_all
    intro x
    have h : Continuous (fun v => capH v x) := by
      simpa only [Function.comp_def,Function.uncurry_apply_pair] using
        capH_cont.comp (show Continuous (fun v : ℝ => (v,x)) by fun_prop)
    exact (h.sub (capScore_continuous 4)).pow 2

theorem window_integral (f : ℝ → ℝ) :
    (∫ v in windowSet, f v ∂standardG) = ∫ v in (-1/2:ℝ)..1/2, phi v * f v := by
  rw [← integral_indicator windowSet_meas,
    integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)]
  have he (v : ℝ) : gaussianPDFReal 0 1 v • windowSet.indicator f v =
      windowSet.indicator (fun x => phi x*f x) v := by
    by_cases hv : v ∈ windowSet <;> simp [hv,phi,smul_eq_mul]
  simp_rw [he]
  rw [integral_indicator windowSet_meas,windowSet,integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by norm_num)]

theorem windowProb_bound : windowProb ≤ 0.384 := by
  have hp : phi 0 ≤ 0.399 := by
    have hu : capBiasUnit ≤ 0.798 := by nlinarith [biasUnit_bounds.2.1]
    linarith only [hu,capBiasUnit_density]
  have h := window_integral (fun _ => 1)
  rw [setIntegral_const,smul_eq_mul,mul_one] at h
  simp only [mul_one] at h
  rw [windowProb,h]
  let g := fun x : ℝ => (0.399:ℝ) * (1-x^2/2+x^4/8)
  have hi : Continuous g := by unfold g; fun_prop
  apply le_trans (intervalIntegral.integral_mono_on (by norm_num) (phi_cont.intervalIntegrable _ _)
    (hi.intervalIntegrable _ _) ?_)
  · unfold g
    simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
      [intervalIntegral.integral_add,intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,
        intervalIntegral.integral_div,integral_pow,intervalIntegral.integral_const]
    norm_num
  · intro x _
    have he : phi x = phi 0 * Real.exp (-(x^2/2)) := by simp [phi_eq,neg_div]
    rw [he]
    apply mul_le_mul hp _ (Real.exp_pos _).le (by norm_num)
    apply (quadratic_neg_exp (show 0 ≤ x^2/2 by positivity)).trans
    exact le_of_eq (by ring)

end
end V8.RealModel
