import V8Math.BatchMinimax
import V8Math.ReverseRisk

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {N m l : ℕ} {ε u η : ℝ}

theorem QueryStrategy.pair_lower (q : QueryStrategy N m)
    {G A B : Measure ℝ} (h : HardPair q.policy q.seed.law G A B 0 u ε η)
    (hu : |u| ≤ 1) (hη : 0 ≤ η) : u^2*(1-2*η) ≤ q.risk ε := by
  have h1 := q.loss_le (show 0+u ∈ Icc (-1:ℝ) 1 by rw [zero_add];exact abs_le.mp hu) h.plus
  have h2 := q.loss_le (show 0-u ∈ Icc (-1:ℝ) 1 by
    rw [zero_sub];exact abs_le.mp (by rw [abs_neg];exact hu)) h.minus
  have hh : u^2*(1-2*η) ≤ (q.loss (0+u) A + q.loss (0-u) B)/2 :=
    h.risk hη q.action_meas q.bounded
  linarith only [h1,h2,hh]

theorem Edge.minimax_lower (p : Edge) (N m l : ℕ) :
    p.u^2*(1-2*p.η N m l) ≤ batchMinimax N m (l+1) p.ε := by
  apply batch_lower
  rintro q ⟨c⟩
  exact q.pair_lower (p.pair _ _ _ c.inBatches) p.u_bound (p.η_nn _ _ _)

/-- A finite lower bound with the threshold still free. -/
theorem uniform_batch_lower (he : ε ∈ Ioc (0:ℝ) (1/2)) {B : ℝ} (hb : 128 ≤ B) (N m l : ℕ) :
    let p : Edge := ⟨ε,B,he,hb⟩
    (√(1-(1/B)^2)*((1-8/B^2)*radius ε/B-p.β))^2 *
      (1-2*(2^67*effective N m l B*ε^2*phi B/B^5)) ≤ batchMinimax N m (l+1) ε :=
  (Edge.mk ε B he hb).minimax_lower N m l

end
end V8.RealModel
