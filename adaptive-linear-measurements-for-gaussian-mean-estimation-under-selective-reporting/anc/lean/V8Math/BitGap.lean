import V8Math.BitMillion

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem eventProb_neg (x : ℝ) {E : Set ℝ} (he : MeasurableSet E) :
    eventProb (-x) ((fun y : ℝ => -y) ⁻¹' E) = eventProb x E := by
  rw [eventProb,eventProb,Measure.real_def,← Measure.map_apply measurable_neg he,
    gaussianReal_map_neg,neg_neg]
  rfl

theorem event_high_reflect (a : ℝ) : eventHigh (1-a) = 1-eventLow a := by
  rw [event_high_eq,event_low_eq,sub_sub_cancel,min_comm]
  ring

theorem event_rare {a : ℝ} (ha : a ≤ 1/2) :
    eventLow a = a/2 ∧ eventHigh a = 1.5*a := by
  exact ⟨max_eq_left (by linarith),min_eq_left (by linarith)⟩

theorem event_frequent {a : ℝ} (ha : 1/2 ≤ a) :
    eventLow a = 1.5*a-0.5 ∧ eventHigh a = 0.5*a+0.5 := by
  exact ⟨max_eq_right (by linarith),min_eq_right (by linarith)⟩

namespace PrivateBit

def root (d : ℝ) := Real.log 3/d-d/2
def gap (d : ℝ) := Q (root d)/2-1.5*Q (root d+d)

theorem roots : 1.8845 < root 0.41-0.59 ∧ root 0.41-0.59 < 1.8846 ∧
    4 < root 0.339+1 ∧ root 0.339+1 < 4.08 := by
  unfold root
  norm_num
  constructor
  · linarith [Real.log_three_gt_d9]
  refine ⟨?_,?_,?_⟩ <;> linarith [Real.log_three_gt_d9,Real.log_three_lt_d9]

theorem lower_gap : gap 0.41 < 0.000397 := by
  have hl := Q_anti (show 2.4745 < root 0.41 by linarith [roots.1])
  have hu := Q_anti (show root 0.41+0.41 < 2.8846 by linarith [roots.2.1])
  unfold gap
  linarith [lower_site_gap]

theorem upper_gap : gap 0.339 < 0.001 := by
  have h := Q_anti (show 3 < root 0.339 by linarith [roots.2.2.1])
  unfold gap
  linarith [Q_pos (root 0.339+0.339),upper_site_gap]

variable {E : Set ℝ} {x y c : ℝ}

theorem linear_gap (h : x < y) (he : MeasurableSet E) :
    eventProb y E/2-1.5*eventProb x E ≤ gap (y-x) := by
  have hp := sub_pos.mpr h
  have hh : shiftRatio x y (y+root (y-x)) = 3 := by
    rw [shiftRatio,root,show (y-x)*(y+(Real.log 3/(y-x)-(y-x)/2)-(x+y)/2) =
      Real.log 3 by field_simp;ring,Real.exp_log (by norm_num)]
  have ht := gaussian_test h.le (y+root (y-x)) he
  rw [hh,add_sub_cancel_left,show y+root (y-x)-x = root (y-x)+(y-x) by ring] at ht
  unfold gap
  linarith

theorem complement_gap (h : x < y) (he : MeasurableSet E) :
    (1-eventProb x E)/2-1.5*(1-eventProb y E) ≤ gap (y-x) := by
  have hh := linear_gap (neg_lt_neg h) (measurable_neg he.compl)
  rw [eventProb_neg _ he.compl,eventProb_neg _ he.compl,eventProb_compl _ he,
    eventProb_compl _ he,neg_sub_neg] at hh
  exact hh

theorem straddle_gap (h : x < y) (hd : y-x ≤ 0.41) (he : MeasurableSet E)
    (ha : eventProb x E ≤ 1/2) (hb : 1/2 ≤ eventProb y E) :
    eventLow (eventProb y E)-eventHigh (eventProb x E) < -0.25 := by
  rw [(event_rare ha).2,(event_frequent hb).1]
  have hh := (event_change_up h.le he).trans
    (mul_le_mul peak_interval.2.le hd (sub_nonneg.mpr h.le) (by norm_num))
  linarith

theorem straddle_down {a b : ℝ} (ha : 1/2 ≤ a) (hb : b ≤ 1/2) :
    eventLow b-eventHigh a ≤ -0.5 := by
  rw [(event_rare hb).1,(event_frequent ha).2]
  linarith

theorem interval_gap (h : x < y) (hd : y-x ≤ 0.41) (he : MeasurableSet E)
    (hc : 0 ≤ c) (hg : gap (y-x) ≤ c) :
    eventLow (eventProb y E)-eventHigh (eventProb x E) ≤ c := by
  rcases le_total (eventProb x E) (1/2) with ha|ha <;>
    rcases le_total (eventProb y E) (1/2) with hb|hb
  · rw [(event_rare ha).2,(event_rare hb).1]
    exact (linear_gap h he).trans hg
  · linarith [straddle_gap h hd he ha hb]
  · linarith [straddle_down ha hb]
  · rw [(event_frequent ha).2,(event_frequent hb).1]
    linarith [(complement_gap h he).trans hg]

end PrivateBit

end
end V8.RealModel
