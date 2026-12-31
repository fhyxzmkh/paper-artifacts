import V8Math.ThresholdLarge
import V8Math.PaperBatchLower

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {N m l : ℕ} {ε x z : ℝ}

theorem LinearWindow.large_lower (h : LinearWindow N m l ε x z) :
    (1-2^81/x^2)*(radius ε^2/x^2) ≤ batchMinimax N m (l+1) ε := by
  have ha : radius ε^2/x^2 ≤ h.hard.a^2/h.hard.B^2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos h.Bp _)
      (pow_le_pow_left₀ h.Bp.le h.B_upper _)
  have he : ε^2 ≤ 4*radius ε^2 := by
    nlinarith [(radius_compare h.sel).1,h.ep]
  have hv : 2^79*ε^2/x^4 ≤ 2^81/x^2*(radius ε^2/x^2) := by
    have hp := h.xp
    field_simp
    linarith
  apply le_trans _ (h.hard.minimax_lower N m l)
  apply le_trans _ (h.hard.lower_adjustment (h.hard.η_nn N m l) h.B_entropy)
  rw [sub_mul,one_mul]
  exact sub_le_sub ha (h.remainder.trans hv)

def weakLeading (m : ℕ) (ε : ℝ) := radius ε^2/(2*log (m*ε^2))

theorem weak_large_bounds {r : ℕ} (hr : 0 < r) (hm : m ≤ N)
    (he : ε ∈ Ioc (0:ℝ) (1/2)) (hs : 1 ≤ (m:ℝ)*ε^2) (hx : 256 ≤ logScale (m*ε^2)) :
    let L := logScale (m*ε^2)
    (1-2^81/L^2)*weakLeading m ε ≤ batchMinimax N m r ε ∧
    batchMinimax N m r ε ≤ subsetMinimax N m r ε ∧
    subsetMinimax N m r ε ≤ thresholdMinimax m ε ∧
    thresholdMinimax m ε ≤ countRisk m ε (L-2) ∧
    countRisk m ε (L-2) ≤ (1+32/L)*weakLeading m ε := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have h := window_of_log hm he hs hx l
  have hw : weakLeading m ε = radius ε^2/logScale (m*ε^2)^2 := by
    rw [weakLeading,logScale_sq hs]
  rw [hw]
  exact ⟨h.large_lower,batch_le_subset _ _ _ _,subset_threshold he.1.le hr hm,
    threshold_le _ _ _,loose_threshold he hx h.base⟩

end
end V8.RealModel
