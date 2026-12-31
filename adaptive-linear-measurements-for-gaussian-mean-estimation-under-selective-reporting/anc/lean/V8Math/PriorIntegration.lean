import V8Math.CosinePrior

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def priorAverage (f : ℝ → ℝ) := ∫ t in (-1:ℝ)..1, priorDensity t * f t

def priorSlope (m m' : ℝ → ℝ) (t : ℝ) :=
  priorRoot t*priorFlux t*m t+priorDensity t*m' t

theorem prior_expect_const (c : ℝ) : priorAverage (fun _ => c) = c := by
  rw [priorAverage,intervalIntegral.integral_mul_const,prior_total,one_mul]

theorem prior_nonneg (t : ℝ) : 0 ≤ priorDensity t := sq_nonneg _

theorem prior_slope {m m' : ℝ → ℝ}
    (hm : ∀ t ∈ Icc (-1:ℝ) 1, HasDerivAt m (m' t) t)
    (hi : IntervalIntegrable (priorSlope m m') volume (-1) 1) :
    (∫ t in (-1:ℝ)..1, priorSlope m m' t) = 0 := by
  have hd (t : ℝ) (ht : t ∈ uIcc (-1:ℝ) 1) :
      HasDerivAt (fun s => priorDensity s*m s) (priorSlope m m' t) t := by
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
    exact (prior_deriv t).mul (hm t ht)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,
    prior_boundary.1,prior_boundary.2,zero_mul,zero_mul,sub_zero]

theorem prior_average_nonneg {f : ℝ → ℝ} (hf : ∀ t ∈ Icc (-1:ℝ) 1, 0 ≤ f t) :
    0 ≤ priorAverage f := by
  rw [priorAverage,intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  exact setIntegral_nonneg measurableSet_Ioc (fun t ht =>
    mul_nonneg (prior_nonneg t) (hf t (Ioc_subset_Icc_self ht)))

theorem prior_additive_bound {w R I : ℝ} (hw : 0 < w) (hi : 0 ≤ I)
    (h : ∀ c : ℝ, 2*c*w ≤ c^2*R + I + π^2) :
    w^2/(I+π^2) ≤ R := by
  have hp : 0 < I+π^2 := by positivity
  have hh := h ((I+π^2)/w)
  field_simp at hh
  rw [div_le_iff₀ hp]
  apply le_of_mul_le_mul_left _ hp
  linarith

end
end V8.RealModel
