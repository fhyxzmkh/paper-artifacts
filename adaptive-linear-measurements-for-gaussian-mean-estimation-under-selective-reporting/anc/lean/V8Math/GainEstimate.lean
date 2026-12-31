import V8Math.GainReadings

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {n k j : ℕ} {ε : ℝ} {S : Type} [MeasurableSpace S]

def GainRule.error (d : GainRule) (ε : ℝ) (x : GainInputs n k j) :=
  let t := gainPilot n x.1
  t/(capBiasUnit*ε)+ε*((∑ i, d.value (translateTriple (-t) (x.2.1 i)))+
    ∑ i, d.score (x.2.2 i-t))

theorem signRule_value (p : Group3) : signRule.value p = gainT p := by
  unfold GainRule.value gainT
  by_cases hp : signVariance < splitGain (groupU p)
  · rw [ite_eq_left hp,ite_eq_left (show groupU p ∈ signRule.split from hp)];rfl
  · rw [ite_eq_right hp,ite_eq_right (show groupU p ∉ signRule.split from hp)];rfl

theorem signRule_error (ε : ℝ) (x : GainInputs n k j) :
    signRule.error ε x = gainTotalError ε x := by
  simp only [GainRule.error,signRule_value]
  rfl

theorem gain_triple_center (μ : ℝ) (y : GainSite n k j → ℝ) (i : Fin k) :
    translateTriple (-(gainSampleMean y-μ)) ((gainInputs μ y).2.1 i) =
    translateTriple (-gainSampleMean y) (gainSampleTriple y i) := by
  simp only [gainInputs,gainSampleTriple,translateTriple,finTriple,gainMember]
  congr 1
  · ring
  · congr 1 <;> ring

theorem GainRule.output (d : GainRule) (hn : 0 < (n:ℝ)) (he : 0 < ε) (μ : ℝ)
    (y : GainSite n k j → ℝ) (s : S) :
    planOutput (d.plan n k j ε S) (s,y) =
      clipLocation (μ+capBiasUnit*ε*d.error ε (gainInputs μ y)) := by
  change clipLocation (d.decode n ε (pilotAnswers (d.plan n k j ε S) (s,y))
    (secondAnswers (d.plan n k j ε S) (s,y))) = _
  have hs (i : Fin j) : (gainInputs μ y).2.2 i-(gainSampleMean y-μ) =
      y (.inr (.inr i))-gainSampleMean y := by
    change y (.inr (.inr i))-μ-(gainSampleMean y-μ) = _
    ring
  simp only [GainRule.decode,gain_read_mean,gain_read_pair,gain_read_single,gain_read_second,
    GainRule.actual,GainRule.error,gain_read_pilot hn,gain_triple_center,hs]
  unfold gainSampleTriple finTriple
  congr 1
  have := biasUnit_pos
  field_simp
  ring

theorem signRule_output (hn : 0 < (n:ℝ)) (he : 0 < ε) (μ : ℝ)
    (y : GainSite n k j → ℝ) (s : S) :
    planOutput (signRule.plan n k j ε S) (s,y) =
      clipLocation (μ+capBiasUnit*ε*gainTotalError ε (gainInputs μ y)) := by
  rw [signRule.output hn he μ,signRule_error]

end
end V8.RealModel
