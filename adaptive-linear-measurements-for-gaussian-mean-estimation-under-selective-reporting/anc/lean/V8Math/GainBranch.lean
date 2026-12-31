import V8Math.GainStrips
import V8Math.ShiftPairLaw

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def gainSplitValue (p : Group3) := rawSignScore p.1+rawSignScore p.2.1
def gainSpareValue (p : Group3) := gainMean (groupU p)+rawSignScore p.2.2

theorem gain_branch_gap (p : Group3) :
    |gainSplitValue p-gainSpareValue p| ≤ 2+|rawSignScore p.2.2| := by
  have he : gainSplitValue p-gainSpareValue p =
      (2*oddGaussianTail (groupU p)-(signStep p.1+signStep p.2.1))-rawSignScore p.2.2 := by
    rw [gainSplitValue,gainSpareValue,gainMean,rawSignScore,rawSignScore,groupU]
    field_simp
    ring
  rw [he]
  apply (abs_sub _ _).trans
  apply add_le_add_left
  obtain ⟨hl,hr⟩ := abs_le.mp (oddGaussianTail_bound (groupU p))
  have hs (x y : ℝ) (hxy : 0 ≤ x+y) : 0 ≤ signStep x+signStep y := by
    unfold signStep
    split_ifs <;> linarith
  obtain ⟨h₁,h₂⟩ := abs_le.mp (signStep_bound p.1)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (signStep_bound p.2.1)
  rcases le_total 0 (p.1+p.2.1) with h|h
  · have hu : 0 ≤ groupU p := div_nonneg h (by positivity)
    rw [abs_le]
    constructor <;> linarith [hs p.1 p.2.1 h,oddGaussianTail_nonneg hu]
  · have hu : groupU p ≤ 0 := div_nonpos_of_nonpos_of_nonneg h (by positivity)
    have hn := (oddGaussianTail_strictMono.monotone hu).trans_eq oddGaussianTail_zero
    have ht := hs (-p.1) (-p.2.1) (by linarith)
    rw [signStep_odd,signStep_odd] at ht
    rw [abs_le]
    constructor <;> linarith

theorem groupU_translate (p : Group3) (t : ℝ) :
    groupU (translateTriple t p) = groupU p+√2*t := by
  simp only [groupU,translateTriple]
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem raw_score_change (x t : ℝ) :
    |rawSignScore (x+t)-rawSignScore x| ≤ capBiasUnit*|t|+signCost t x := by
  rw [show rawSignScore (x+t)-rawSignScore x = capBiasUnit*t-(signStep (x+t)-signStep x) by
    unfold rawSignScore;ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos biasUnit_pos]
  exact add_le_add le_rfl (signStep_change t x)

theorem gainMean_change (p : Group3) (t : ℝ) :
    |gainMean (groupU (translateTriple t p))-gainMean (groupU p)| ≤
      2*capBiasUnit*|t|+2*capBiasUnit*(√2*|t|) := by
  have he : gainMean (groupU (translateTriple t p))-gainMean (groupU p) =
      2*capBiasUnit*t-2*(oddGaussianTail (groupU p+√2*t)-oddGaussianTail (groupU p)) := by
    rw [groupU_translate,gainMean,gainMean]
    linear_combination capBiasUnit*t*Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have ht := oddGaussianTail_change (groupU p+√2*t) (groupU p)
  rw [add_sub_cancel_left,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at ht
  rw [he]
  apply (abs_sub _ _).trans
  simp only [abs_mul,abs_of_pos biasUnit_pos,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

end
end V8.RealModel
