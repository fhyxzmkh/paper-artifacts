import V8Math.BitMinkowski

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem event_tilt_right {x y k T : ℝ} (h : x ≤ y)
    (hk : Real.exp ((y-x)*(T+(y-x)/2)) ≤ k) {E : Set ℝ} (he : MeasurableSet E) :
    eventProb y E ≤ k*eventProb x E+Q T := by
  have ht := gaussian_test h (T+y) he
  rw [add_sub_cancel_right] at ht
  have hs : shiftRatio x y (T+y) ≤ k := by
    rw [shiftRatio,show T+y-(x+y)/2 = T+(y-x)/2 by ring]
    exact hk
  have hh := mul_le_mul_of_nonneg_right hs (eventProb_mem x E).1
  have hp := mul_nonneg (show 0 ≤ shiftRatio x y (T+y) from (Real.exp_pos _).le)
    (Q_pos (T+y-x)).le
  linarith only [ht,hh,hp]

theorem event_tilt {x y k d T : ℝ} (ht : 0 ≤ T) (h : |y-x| ≤ d)
    (hk : Real.exp (d*(T+d/2)) ≤ k) {E : Set ℝ} (he : MeasurableSet E) :
    eventProb y E ≤ k*eventProb x E+Q T := by
  have hd := (abs_nonneg _).trans h
  have hh : Real.exp (|y-x| * (T+|y-x|/2)) ≤ k := by
    refine le_trans (Real.exp_le_exp.mpr ?_) hk
    gcongr
  rcases le_total x y with ha|ha
  · rw [abs_of_nonneg (sub_nonneg.mpr ha)] at hh
    exact event_tilt_right ha hh he
  · rw [abs_of_nonpos (sub_nonpos.mpr ha),neg_sub] at hh
    have hb := event_tilt_right (neg_le_neg ha) (T := T) (k := k) (by rwa [neg_sub_neg])
      (measurable_neg he)
    rwa [eventProb_neg _ he,eventProb_neg _ he] at hb

theorem Encoder.tilt (f : Encoder) {x y k d T : ℝ} (ht : 0 ≤ T) (h : |y-x| ≤ d)
    (hk : Real.exp (d*(T+d/2)) ≤ k) : f.meanBit y ≤ k*f.meanBit x+Q T := by
  have hy := (f.chance_integral (gaussianReal y 1)).1
  have hx := (f.chance_integral (gaussianReal x 1)).1
  have hh := integral_mono hy ((hx.const_mul k).add (integrable_const (Q T)))
    (fun z => event_tilt ht h hk (f.level_meas z))
  simp only [Pi.add_apply] at hh
  rw [integral_add (hx.const_mul _) (integrable_const _),integral_const_mul,
    (f.chance_integral _).2,(f.chance_integral _).2,integral_const,probReal_univ,one_smul] at hh
  exact hh

theorem event_sandwich {x y d T : ℝ} (ht : 0 ≤ T) (h : |y-x| ≤ d)
    (hk : Real.exp (d*(T+d/2)) ≤ 1.5) {E : Set ℝ} (he : MeasurableSet E) :
    eventLow (eventProb x E)-Q T ≤ eventProb y E ∧
      eventProb y E ≤ eventHigh (eventProb x E)+Q T := by
  have hh := h
  rw [abs_sub_comm] at hh
  have h₁ := event_tilt ht h hk he
  have h₂ := event_tilt ht hh hk he
  have h₃ := event_tilt ht h hk he.compl
  have h₄ := event_tilt ht hh hk he.compl
  rw [eventProb_compl _ he,eventProb_compl _ he] at h₃ h₄
  have ha := (eventProb_mem x E).1
  have hb := (eventProb_mem x E).2
  constructor
  · rw [eventLow,sub_le_iff_le_add]
    apply max_le <;> linarith [Q_pos T]
  · rw [eventHigh,← sub_le_iff_le_add]
    apply le_min <;> linarith [Q_pos T]

end
end V8.RealModel
