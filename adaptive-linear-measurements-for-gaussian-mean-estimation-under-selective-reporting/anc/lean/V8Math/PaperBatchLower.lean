import V8Math.BatchScale
import V8Math.PairMinimax

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {N m l : ℕ} {ε x z : ℝ}

theorem LinearWindow.remainder (h : LinearWindow N m l ε x z) :
    (76+18*2^70)*ε^2/batchCut z^4 ≤ 2^79*ε^2/x^4 := by
  have hx := h.xp
  have hb := h.Bp
  have hh := pow_le_pow_left₀ hx.le (show x ≤ 2*batchCut z by linarith [h.B_half,h.z_lower]) 4
  rw [div_le_div_iff₀ (pow_pos hb _) (pow_pos hx _)]
  have hs := mul_le_mul_of_nonneg_left hh (show 0 ≤ (76+18*2^70)*ε^2 by positivity)
  linarith [show 0 ≤ ε^2*batchCut z^4 by positivity]

theorem LinearWindow.risk_lower (h : LinearWindow N m l ε x z) :
    riskSeries ε z - 2^79*ε^2/x^4 ≤ batchMinimax N m (l+1) ε := by
  apply le_trans _ (h.hard.minimax_lower N m l)
  apply le_trans _ (h.hard.lower_adjustment (h.hard.η_nn N m l) h.B_entropy)
  exact sub_le_sub h.series_le h.remainder

/-- Lower half of the all-batch expansion. Here r is the number of batches.
    No upper restriction on r is needed. -/
theorem paper_batch_lower {r : ℕ} (hr : 1 ≤ r) (hn : m ≤ N)
    (he : ε ∈ Ioc (0:ℝ) (1/2)) (hm : 1 ≤ (m:ℝ)*ε^2)
    (hx : 256 ≤ logScale (m*ε^2)) :
    let L := logScale (m*ε^2)
    let z := logScale (effective N m (r-1) L * ε^2)
    riskSeries ε z - 2^79*ε^2/L^4 ≤ batchMinimax N m r ε := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  exact (window_of_log hn he hm hx l).risk_lower

theorem uniform_risk_lower :
    ∀ᶠ t : ℝ in atTop, ∀ (N m r : ℕ) (ε : ℝ), 1 ≤ r → m ≤ N →
      ε ∈ Ioc (0:ℝ) (1/2) → t ≤ m*ε^2 →
      let L := logScale (m*ε^2)
      let z := logScale (effective N m (r-1) L * ε^2)
      riskSeries ε z - batchMinimax N m r ε ≤ 2^79*ε^2/L^4 := by
  obtain ⟨c,hc⟩ := eventually_atTop.1 (logScale_tendsto.eventually (eventually_ge_atTop 256))
  filter_upwards [eventually_ge_atTop c,eventually_ge_atTop (1:ℝ)] with t ht ht'
  intro N m r ε hr hn he hb
  exact sub_le_comm.mp (paper_batch_lower hr hn he (ht'.trans hb) (hc _ (ht.trans hb)))

end
end V8.RealModel
