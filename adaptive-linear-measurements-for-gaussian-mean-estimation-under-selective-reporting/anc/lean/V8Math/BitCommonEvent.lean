import V8Math.BitGap

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace PrivateBit

def supportValue (l a p q c d : ℝ) :=
  eventLow q/l-eventHigh p+a*(eventLow d-eventHigh c)

variable {E : Set ℝ} {x y l a : ℝ}

theorem upper_pair (he : MeasurableSet E) :
    eventLow (eventProb 1 E)-eventHigh (eventProb 0.661 E) ≤ 0.001 := by
  apply interval_gap (by norm_num) (by norm_num) he (by norm_num)
  rw [show (1:ℝ)-0.661 = 0.339 by norm_num]
  exact upper_gap.le

theorem lower_pair (he : MeasurableSet E) :
    eventLow (eventProb (-0.59) E)-eventHigh (eventProb (-1) E) ≤ 0.0005 := by
  apply interval_gap (by norm_num) (by norm_num) he (by norm_num)
  rw [show (-0.59:ℝ)- -1 = 0.41 by norm_num]
  exact lower_gap.le.trans (by norm_num)

theorem initial_mass (he : MeasurableSet E) (hy : y ∈ Icc (-1:ℝ) 1)
    (hh : 1/2 ≤ eventProb y E) : Q 2 ≤ eventProb (-1) E := by
  have ht := gaussian_test hy.1 1 he
  rw [show (1:ℝ)- -1 = 2 by norm_num] at ht
  have hz : Q 0 = 1/2 := by
    have h := standardG_tail_symmetry 0
    rw [neg_zero] at h
    linarith
  have hq := Q_anti.antitone (sub_nonneg.mpr hy.2)
  apply le_of_mul_le_mul_left _ (show 0 < shiftRatio (-1) y 1 from Real.exp_pos _)
  linarith

set_option maxRecDepth 5000 in
theorem shift_two : shiftRatio (-1) (-0.59) 1 < 2.5 := by
  have ht := expOK_sound 0.8 2 2.5 (by decide +kernel)
  push_cast at ht
  unfold shiftRatio
  apply lt_trans _ ht.2
  exact Real.exp_lt_exp.mpr (by norm_num)

theorem initial_ratio (he : MeasurableSet E) (hh : Q 2 ≤ eventProb (-1) E) :
    eventProb (-0.59) E < 2.5*eventProb (-1) E := by
  have ht := gaussian_test (show (-1:ℝ) ≤ -0.59 by norm_num) 1 he
  rw [show (1:ℝ)- -1 = 2 by norm_num,show (1:ℝ)- -0.59 = 1.59 by norm_num] at ht
  linarith [coarse_mass.2,mul_le_mul_of_nonneg_right shift_two.le (sub_nonneg.mpr hh)]

theorem common_first (he : MeasurableSet E) (hl : 1.001 ≤ l)
    (ha : a ∈ Icc (0:ℝ) 0.03) (hz : 2.2 ≤ l → a = 0)
    (hp : 1/2 ≤ eventProb (-1) E) :
    supportValue l a (eventProb (-1) E) (eventProb (-0.59) E)
      (eventProb 0.661 E) (eventProb 1 E) ≤ 0 := by
  have ht : a*(eventLow (eventProb 1 E)-eventHigh (eventProb 0.661 E)) ≤ 0.03*0.001 :=
    (mul_le_mul_of_nonneg_left (upper_pair he) ha.1).trans
      (mul_le_mul_of_nonneg_right ha.2 (by norm_num))
  have hu : 0.75 ≤ eventHigh (eventProb (-1) E) := by rw [(event_frequent hp).2];linarith
  have hh := mul_le_mul_of_nonneg_left hu (show 0 ≤ l-1 by linarith)
  have hdiv : eventLow (eventProb (-0.59) E)/l-eventHigh (eventProb (-1) E) ≤
      (0.0005-0.75*(l-1))/l := by
    rw [sub_le_iff_le_add,div_le_iff₀ (by linarith),add_mul,div_mul_cancel₀ _ (by linarith)]
    linarith only [hh,lower_pair he]
  unfold supportValue
  rcases le_or_gt 2.2 l with hr|hr
  · rw [hz hr,zero_mul,add_zero]
    exact hdiv.trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  · have hd : (0.0005-0.75*(l-1))/l ≤ -(0.03*0.001) := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith

theorem remaining_common (he : MeasurableSet E) (hl : 1.001 ≤ l)
    (ha : a ∈ Icc (0:ℝ) 0.03) (hp : eventProb (-1) E ≤ 1/2)
    (h : 1/2 ≤ eventProb (-0.59) E ∨ 1/2 ≤ eventProb 0.661 E ∨ 1/2 ≤ eventProb 1 E) :
    supportValue l a (eventProb (-1) E) (eventProb (-0.59) E)
      (eventProb 0.661 E) (eventProb 1 E) ≤ 0 := by
  have ht : a*(eventLow (eventProb 1 E)-eventHigh (eventProb 0.661 E)) ≤ 0.03*0.001 :=
    (mul_le_mul_of_nonneg_left (upper_pair he) ha.1).trans
      (mul_le_mul_of_nonneg_right ha.2 (by norm_num))
  have hh : 0 ≤ eventLow (eventProb (-0.59) E) :=
    le_trans (div_nonneg (eventProb_mem _ _).1 (by norm_num : (0:ℝ) ≤ 2)) (le_max_left _ _)
  have hd := div_le_self hh (show 1 ≤ l by linarith)
  unfold supportValue
  rcases le_or_gt (1/2) (eventProb (-0.59) E) with hq|hq
  · linarith [straddle_gap (by norm_num) (by norm_num) he hp hq]
  have h₁ : Q 2 ≤ eventProb (-1) E := by
    rcases h.resolve_left (not_le.mpr hq) with h₁|h₁
    · exact initial_mass he (by constructor <;> norm_num) h₁
    · exact initial_mass he (by constructor <;> norm_num) h₁
  rw [(event_rare hp).2,(event_rare hq.le).1]
  rw [(event_rare hq.le).1] at hd
  linarith [initial_ratio he h₁,coarse_mass.1]

end PrivateBit

end
end V8.RealModel
