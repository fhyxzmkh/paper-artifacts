import V8Math.GainBranch

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def gainJump (l r t : ℝ) (p : Group3) :=
  (gateStrip l r (√2*t)).indicator (fun _ => (1:ℝ)) (groupU p)*(2+|rawSignScore p.2.2|)

def gainMotion (t : ℝ) (p : Group3) :=
  (3*capBiasUnit*|t|+2*capBiasUnit*(√2*|t|))+
    signCost t p.1+signCost t p.2.1+signCost t p.2.2

theorem split_change (p : Group3) (t : ℝ) :
    |gainSplitValue (translateTriple t p)-gainSplitValue p| ≤ gainMotion t p := by
  simp only [gainSplitValue,translateTriple,gainMotion,add_sub_add_comm]
  apply (abs_add_le _ _).trans
  have hp := biasUnit_pos
  linarith only [raw_score_change p.1 t,raw_score_change p.2.1 t,signCost_nonneg t p.2.2,
    show 0 ≤ capBiasUnit*|t| by positivity, show 0 ≤ capBiasUnit*(√2*|t|) by positivity]

theorem spare_change (p : Group3) (t : ℝ) :
    |gainSpareValue (translateTriple t p)-gainSpareValue p| ≤ gainMotion t p := by
  rw [gainSpareValue,gainSpareValue,add_sub_add_comm]
  apply (abs_add_le _ _).trans
  unfold gainMotion
  have h : |rawSignScore (translateTriple t p).2.2-rawSignScore p.2.2| ≤
      capBiasUnit*|t|+signCost t p.2.2 := raw_score_change _ _
  linarith only [gainMean_change p t,h,signCost_nonneg t p.1,signCost_nonneg t p.2.1]

theorem gainT_change {l r : ℝ}
    (h : ∀ v, signVariance < splitGain v ↔ l < |v| ∧ |v| < r) (t : ℝ) (p : Group3) :
    |gainT (translateTriple t p)-gainT p| ≤ gainMotion t p+gainJump l r t p := by
  have he (x : Group3) : gainT x =
      if signVariance < splitGain (groupU x) then gainSplitValue x else gainSpareValue x := rfl
  rw [he,he,gainJump]
  by_cases hv : groupU p ∈ gateStrip l r (√2*t)
  · rw [indicator_of_mem hv,one_mul]
    split
    · apply (abs_sub_le _ (gainSplitValue p) _).trans
      apply add_le_add (split_change _ _)
      split
      · rw [sub_self,abs_zero];positivity
      · exact gain_branch_gap p
    · apply (abs_sub_le _ (gainSpareValue p) _).trans
      apply add_le_add (spare_change _ _)
      split
      · rw [abs_sub_comm];exact gain_branch_gap p
      · rw [sub_self,abs_zero];positivity
  · have hw : signVariance < splitGain (groupU (translateTriple t p)) ↔
        signVariance < splitGain (groupU p) := by
      rw [groupU_translate,h,h];exact gateStrip_avoid hv
    rw [indicator_of_notMem hv,zero_mul,add_zero]
    by_cases hb : signVariance < splitGain (groupU p)
    · rw [ite_eq_left (hw.mpr hb),ite_eq_left hb]
      exact split_change p t
    · rw [ite_eq_right (mt hw.mp hb),ite_eq_right hb]
      exact spare_change p t

end
end V8.RealModel
