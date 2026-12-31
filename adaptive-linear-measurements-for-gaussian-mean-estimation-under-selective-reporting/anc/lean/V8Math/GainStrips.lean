import V8Math.GainCuts

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def cutStrip (c t : ℝ) := uIcc c (c-t)
def gateStrip (l r t : ℝ) :=
  (cutStrip l t ∪ cutStrip (-l) t) ∪ (cutStrip r t ∪ cutStrip (-r) t)

theorem cutStrip_meas (c t : ℝ) : MeasurableSet (cutStrip c t) := measurableSet_uIcc

theorem gateStrip_meas (l r t : ℝ) : MeasurableSet (gateStrip l r t) :=
  ((cutStrip_meas _ _).union (cutStrip_meas _ _)).union
    ((cutStrip_meas _ _).union (cutStrip_meas _ _))

theorem cutStrip_cost (c t : ℝ) : standardG.real (cutStrip c t) ≤ phi 0*|t| := by
  simpa only [cutStrip,sub_sub_cancel] using normal_interval c (c-t)

theorem gateStrip_cost (l r t : ℝ) :
    standardG.real (gateStrip l r t) ≤ 2*capBiasUnit*|t| := by
  refine (measureReal_union_le _ _).trans ((add_le_add (measureReal_union_le _ _)
    (measureReal_union_le _ _)).trans ?_)
  rw [← capBiasUnit_density]
  linarith only [cutStrip_cost l t,cutStrip_cost (-l) t,cutStrip_cost r t,cutStrip_cost (-r) t]

theorem cutStrip_avoid {c t x : ℝ} (h : x ∉ cutStrip c t) :
    (x+t < c ↔ x < c) ∧ (c < x+t ↔ c < x) := by
  simp only [cutStrip,mem_uIcc] at h
  grind

theorem gateStrip_avoid {l r t x : ℝ} (h : x ∉ gateStrip l r t) :
    (l < |x+t| ∧ |x+t| < r) ↔ (l < |x| ∧ |x| < r) := by
  simp only [gateStrip,mem_union,not_or] at h
  have h₁ := cutStrip_avoid h.1.1
  have h₂ := cutStrip_avoid h.1.2
  have h₃ := cutStrip_avoid h.2.1
  have h₄ := cutStrip_avoid h.2.2
  simp only [lt_abs,abs_lt]
  grind

def signCost (t : ℝ) := (cutStrip 0 t).indicator (fun _ => (2:ℝ))

theorem signCost_int (t : ℝ) : Integrable (signCost t) standardG :=
  (integrable_const _).indicator (cutStrip_meas _ _)

theorem signCost_nonneg (t x : ℝ) : 0 ≤ signCost t x := by
  rw [signCost,indicator]
  split <;> norm_num

theorem signCost_mean (t : ℝ) : (∫ x, signCost t x ∂standardG) ≤ capBiasUnit*|t| := by
  rw [signCost,integral_indicator_const _ (cutStrip_meas _ _),smul_eq_mul,← capBiasUnit_density]
  linarith only [cutStrip_cost 0 t]

theorem signStep_change (t x : ℝ) : |signStep (x+t)-signStep x| ≤ signCost t x := by
  by_cases hx : x ∈ cutStrip 0 t
  · rw [signCost,indicator_of_mem hx]
    exact (abs_sub _ _).trans (by linarith [signStep_bound (x+t),signStep_bound x])
  · simp only [signCost,indicator_of_notMem hx,signStep,(cutStrip_avoid hx).1,
      (cutStrip_avoid hx).2,sub_self,abs_zero,le_refl]

end
end V8.RealModel
