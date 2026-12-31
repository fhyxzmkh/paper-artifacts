import V8Math.GainProcedure
import V8Math.AxisRefresh

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Classical

variable {n k j : ℕ} {S : Type} [MeasurableSpace S]

def GainRule.value (d : GainRule) (p : Group3) :=
  if groupU p ∈ d.split then d.score p.1+d.score p.2.1
    else gainMean (groupU p)+d.score p.2.2

def gainSampleMean (y : GainSite n k j → ℝ) := (∑ i : Fin n, y (.inl i))/(n:ℝ)
def gainSampleTriple (y : GainSite n k j → ℝ) (i : Fin k) : Group3 :=
  finTriple fun a => y (gainMember n j i a)

theorem GainRule.actual (d : GainRule) (t x y z : ℝ) :
    d.decodePair t (x+y) (if centeredPair t (x+y) ∈ d.split then x else z) =
      d.value (translateTriple (-t) (x,y,z)) := by
  have hu : groupU (translateTriple (-t) (x,y,z)) = centeredPair t (x+y) := by
    simp only [translateTriple,groupU,centeredPair];ring
  rw [GainRule.decodePair,GainRule.value,hu]
  split <;> simp [translateTriple,sub_eq_add_neg]

theorem gain_read_mean (n k j : ℕ) (ε : ℝ) (d : GainRule) (s : S) (y : GainSite n k j → ℝ) :
    gainInitialMean n (pilotAnswers (d.plan n k j ε S) (s,y)) = gainSampleMean y := by
  change rowRead (gainPilotRow n k j) y/n = _
  simp [gainSampleMean,rowRead,Fintype.sum_sum_type,gainPilotRow]

theorem gain_read_pair (ε : ℝ) (d : GainRule) (s : S) (y : GainSite n k j → ℝ) (i : Fin k) :
    gainTotalPair (pilotAnswers (d.plan n k j ε S) (s,y)) i =
      y (gainMember n j i 0)+y (gainMember n j i 1) := by
  change rowRead (unitRow (gainMember n j i 0)+unitRow (gainMember n j i 1)) y = _
  rw [rowRead_add,rowRead_unit,rowRead_unit]

theorem gain_read_single (ε : ℝ) (d : GainRule) (s : S) (y : GainSite n k j → ℝ) (i : Fin j) :
    pilotAnswers (d.plan n k j ε S) (s,y) (.inl (some (.inr i))) = y (.inr (.inr i)) :=
  rowRead_unit _ _

theorem gain_read_second (ε : ℝ) (d : GainRule) (s : S) (y : GainSite n k j → ℝ) (i : Fin k) :
    secondAnswers (d.plan n k j ε S) (s,y) (.inr i) =
      if centeredPair (gainSampleMean y) (y (gainMember n j i 0)+y (gainMember n j i 1)) ∈ d.split
      then y (gainMember n j i 0) else y (gainMember n j i 2) := by
  change rowRead (d.second n (pilotAnswers (d.plan n k j ε S) (s,y)) (.inr i)) y = _
  rw [GainRule.second,gain_read_mean,gain_read_pair]
  split <;> exact rowRead_unit _ _

theorem gain_read_pilot (hn : 0 < (n:ℝ)) (μ : ℝ) (y : GainSite n k j → ℝ) :
    gainPilot n (gainInputs μ y).1 = gainSampleMean y-μ := by
  change (∑ i : Fin n, (y (.inl i)-μ))/(n:ℝ) = _
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,gainSampleMean]
  field_simp

end
end V8.RealModel
