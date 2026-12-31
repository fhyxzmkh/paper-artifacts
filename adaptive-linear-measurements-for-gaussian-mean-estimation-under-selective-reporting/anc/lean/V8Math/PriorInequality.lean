import V8Math.PriorIntegration

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def PriorIntegrable (f : ℝ → ℝ) :=
  IntervalIntegrable (fun s => priorDensity s * f s) volume (-1) 1

theorem prior_integrable_const (d : ℝ) : PriorIntegrable (fun _ => d) :=
  (priorDensity_cont.mul continuous_const).intervalIntegrable _ _

theorem prior_integrate_bound {m m' r J : ℝ → ℝ} {w : ℝ}
    (hm : ∀ t ∈ Icc (-1:ℝ) 1, HasDerivAt m (m' t) t)
    (hi : IntervalIntegrable (priorSlope m m') volume (-1) 1)
    (hr : PriorIntegrable r) (hj : PriorIntegrable J)
    (c : ℝ) (h : ∀ t ∈ Icc (-1:ℝ) 1,
      2*c*(w*priorDensity t + priorSlope m m' t) ≤
      c^2*(priorDensity t*r t) + priorDensity t*J t + priorFlux t^2) :
    2*c*w ≤ c^2*priorAverage r + priorAverage J + π^2 := by
  have h1 : IntervalIntegrable (fun t => w*priorDensity t) volume (-1) 1 :=
    (continuous_const.mul priorDensity_cont).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun t => priorFlux t^2) volume (-1) 1 :=
    (priorFlux_cont.pow 2).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun t => c^2*(priorDensity t*r t)) volume (-1) 1 :=
    (show IntervalIntegrable _ volume (-1) 1 from hr).const_mul _
  have h4 : IntervalIntegrable (fun t => w*priorDensity t + priorSlope m m' t) volume (-1) 1 :=
    h1.add hi
  have h5 : IntervalIntegrable (fun t => c^2*(priorDensity t*r t)+priorDensity t*J t) volume (-1) 1 :=
    h3.add hj
  have h6 : IntervalIntegrable (fun t => 2*c*(w*priorDensity t + priorSlope m m' t)) volume (-1) 1 :=
    h4.const_mul _
  have h7 : IntervalIntegrable (fun t => c^2*(priorDensity t*r t)+priorDensity t*J t+priorFlux t^2)
      volume (-1) 1 := h5.add h2
  have ht := intervalIntegral.integral_mono_on (by norm_num : (-1:ℝ) ≤ 1) h6 h7 h
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add h1 hi,
    intervalIntegral.integral_const_mul,prior_total,prior_slope hm hi,mul_one,add_zero,
    intervalIntegral.integral_add h5 h2,intervalIntegral.integral_add h3 hj,
    intervalIntegral.integral_const_mul,prior_information] at ht
  exact ht

theorem prior_bayes {m m' r J : ℝ → ℝ} {w : ℝ} (hw : 0 < w)
    (hm : ∀ t ∈ Icc (-1:ℝ) 1, HasDerivAt m (m' t) t)
    (hi : IntervalIntegrable (priorSlope m m') volume (-1) 1)
    (hr : PriorIntegrable r) (hj : PriorIntegrable J)
    (hn : ∀ t ∈ Icc (-1:ℝ) 1, 0 ≤ J t)
    (h : ∀ c : ℝ, ∀ t ∈ Icc (-1:ℝ) 1,
      2*c*(w*priorDensity t + priorSlope m m' t) ≤
      c^2*(priorDensity t*r t) + priorDensity t*J t + priorFlux t^2) :
    w^2/(priorAverage J+π^2) ≤ priorAverage r :=
  prior_additive_bound hw (prior_average_nonneg hn)
    (fun c => prior_integrate_bound hm hi hr hj c (h c))

end
end V8.RealModel
