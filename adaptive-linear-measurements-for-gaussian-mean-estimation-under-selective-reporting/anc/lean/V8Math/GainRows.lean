import V8Math.GainSites

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Classical

structure GainRule where
  split : Set ℝ
  score : ℝ → ℝ
  ms : MeasurableSet split
  mg : Measurable score

def signRule : GainRule := ⟨gainChoice,rawSignScore,gainChoice_meas,rawSignScore_meas⟩

variable {n k j : ℕ}

def gainPilotRow (n k j : ℕ) : GainSite n k j → ℝ
  | .inl _ => 1
  | .inr _ => 0

def gainMember (n j : ℕ) (i : Fin k) (v : Fin 3) : GainSite n k j :=
  .inr (.inl (i,v))

def gainInitial (n k j : ℕ) : GainSlot k j → GainSite n k j → ℝ
  | .inl none => gainPilotRow n k j
  | .inl (some (.inl i)) => unitRow (gainMember n j i 0)+unitRow (gainMember n j i 1)
  | .inl (some (.inr i)) => unitRow (.inr (.inr i))
  | .inr _ => 0

def gainInitialMean (n : ℕ) (a : GainSlot k j → ℝ) := a (.inl none)/n
def gainTotalPair (a : GainSlot k j → ℝ) (i : Fin k) := a (.inl (some (.inl i)))

def GainRule.second (d : GainRule) (n : ℕ) (a : GainSlot k j → ℝ) :
    GainSlot k j → GainSite n k j → ℝ
  | .inl _ => 0
  | .inr i => if centeredPair (gainInitialMean n a) (gainTotalPair a i) ∈ d.split
      then unitRow (gainMember n j i 0) else unitRow (gainMember n j i 2)

def GainRule.decodePair (d : GainRule) (t s v : ℝ) :=
  if centeredPair t s ∈ d.split then d.score (v-t)+d.score (s-v-t)
  else gainMean (centeredPair t s)+d.score (v-t)

def GainRule.decode (d : GainRule) (n : ℕ) (ε : ℝ) (a v : GainSlot k j → ℝ) :=
  gainInitialMean n a+capBiasUnit*ε^2*
    ((∑ i, d.decodePair (gainInitialMean n a) (gainTotalPair a i) (v (.inr i)))+
      ∑ i : Fin j, d.score (a (.inl (some (.inr i)))-gainInitialMean n a))

theorem gainInitialMean_meas (n k j : ℕ) :
    Measurable (gainInitialMean (k := k) (j := j) n) := (measurable_pi_apply _).div_const _

theorem gainTotalPair_meas (j : ℕ) (i : Fin k) :
    Measurable (fun a : GainSlot k j → ℝ => gainTotalPair a i) := measurable_pi_apply _

theorem GainRule.second_meas (d : GainRule) (n : ℕ) (l : GainSlot k j) (z : GainSite n k j) :
    Measurable (fun a => d.second n a l z) := by
  cases l with
  | inl _ => exact measurable_const
  | inr i =>
    have hm : Measurable (fun a : GainSlot k j → ℝ =>
        centeredPair (gainInitialMean n a) (gainTotalPair a i)) :=
      ((gainTotalPair_meas j i).sub ((gainInitialMean_meas n k j).const_mul 2)).div_const _
    simp only [GainRule.second,ite_apply]
    exact Measurable.ite (hm d.ms) measurable_const measurable_const

end
end V8.RealModel
