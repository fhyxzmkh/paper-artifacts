import V8Math.PriorSquare

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω]

/-- t is the normalized coordinate on [-1,1]. S is the score with
    respect to t, so it includes the half-width of the prior. -/
structure PriorModel (Ω : Type) [MeasurableSpace Ω] (w : ℝ) where
  law : ℝ → Measure Ω
  prob : ∀ t, IsProbabilityMeasure (law t)
  err : ℝ → Ω → ℝ
  score : ℝ → Ω → ℝ
  err_lp : ∀ t ∈ Icc (-1:ℝ) 1, MemLp (err t) 2 (law t)
  score_lp : ∀ t ∈ Icc (-1:ℝ) 1, MemLp (score t) 2 (law t)
  centered : ∀ t ∈ Icc (-1:ℝ) 1, (∫ x, score t x ∂law t) = 0
  pairing : ∀ t ∈ Icc (-1:ℝ) 1, HasDerivAt (fun z => ∫ x, err z x ∂law z)
    ((∫ x, err t x * score t x ∂law t)-w) t

namespace PriorModel
variable {w : ℝ} (p : PriorModel Ω w)

def bias (t : ℝ) := ∫ x, p.err t x ∂p.law t
def loss (t : ℝ) := ∫ x, p.err t x^2 ∂p.law t
def info (t : ℝ) := ∫ x, p.score t x^2 ∂p.law t

theorem van_trees (hw : 0 < w) (hb : ContinuousOn (deriv p.bias) (Icc (-1:ℝ) 1))
    (hr : PriorIntegrable p.loss) (hj : PriorIntegrable p.info) :
    w^2/(priorAverage p.info+π^2) ≤ priorAverage p.loss := by
  have hm (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      HasDerivAt p.bias (deriv p.bias t) t := (p.pairing t ht).differentiableAt.hasDerivAt
  have hc : ContinuousOn p.bias (Icc (-1:ℝ) 1) :=
    fun t ht => (hm t ht).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable (priorSlope p.bias (deriv p.bias)) volume (-1) 1 := by
    have hh : ContinuousOn (priorSlope p.bias (deriv p.bias)) (Icc (-1:ℝ) 1) :=
      (((priorRoot_cont.mul priorFlux_cont).continuousOn).mul hc).add (priorDensity_cont.continuousOn.mul hb)
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  refine prior_bayes hw hm hi hr hj (fun t _ => integral_nonneg (fun x => sq_nonneg _)) ?_
  intro c t ht
  let _ := p.prob t
  exact prior_score_bound (p.err_lp t ht) (p.score_lp t ht) (p.centered t ht)
    rfl (p.pairing t ht).deriv c

end PriorModel

end
end V8.RealModel
