import V8Math.GaussianTest
import V8Math.BitEndpoints

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem stdPeak_bound (x : ℝ) : phi x ≤ stdPeak := by
  rw [phi_eq]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith))

theorem Q_drop {a b : ℝ} (h : a ≤ b) : Q a-Q b ≤ stdPeak*(b-a) := by
  rcases h.eq_or_lt with rfl|h
  · simp
  obtain ⟨z,_,hz⟩ := exists_hasDerivAt_eq_slope (f := Q) (a := a) (b := b)
    (fun x => -phi x) h (fun x _ => (dQ x).continuousAt.continuousWithinAt)
    (fun x _ => dQ x)
  rw [eq_div_iff (sub_pos.mpr h).ne'] at hz
  linarith only [hz,mul_le_mul_of_nonneg_right (stdPeak_bound z) (sub_nonneg.mpr h.le)]

theorem event_change_up {x y : ℝ} (hxy : x ≤ y) {E : Set ℝ} (he : MeasurableSet E) :
    eventProb y E - eventProb x E ≤ stdPeak*(y-x) := by
  have h := gaussian_test hxy ((x+y)/2) he
  simp only [shiftRatio,sub_self,mul_zero,Real.exp_zero,one_mul] at h
  apply h.trans
  refine (Q_drop (show (x+y)/2-y ≤ (x+y)/2-x by linarith)).trans_eq ?_
  ring

theorem event_change (x y : ℝ) {E : Set ℝ} (he : MeasurableSet E) :
    |eventProb y E - eventProb x E| ≤ stdPeak*|y-x| := by
  have h {u v : ℝ} (hu : u ≤ v) : |eventProb v E - eventProb u E| ≤ stdPeak*|v-u| := by
    rw [abs_sub_le_iff,abs_of_nonneg (sub_nonneg.mpr hu)]
    refine ⟨event_change_up hu he,?_⟩
    have hh := event_change_up hu he.compl
    rw [eventProb_compl _ he,eventProb_compl _ he] at hh
    linarith
  rcases le_total x y with hh|hh
  · exact h hh
  · rw [abs_sub_comm,abs_sub_comm y]
    exact h hh

theorem event_continuous {E : Set ℝ} (he : MeasurableSet E) :
    Continuous (fun x => eventProb x E) := by
  let k : NNReal := ⟨stdPeak,by linarith [peak_interval.1]⟩
  apply LipschitzWith.continuous (K := k)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq]
  exact event_change _ _ he

theorem event_high_monotone : Monotone eventHigh := by
  intro x y h
  unfold eventHigh
  exact min_le_min (by linarith) (by linarith)

theorem event_low_monotone : Monotone eventLow := by
  intro x y h
  unfold eventLow
  exact max_le_max (by linarith) (by linarith)

theorem event_low_reflect (a : ℝ) : eventLow (1-a) = 1-eventHigh a := by
  rw [event_low_eq,event_high_eq,sub_sub_cancel,min_comm]
  ring

end
end V8.RealModel
