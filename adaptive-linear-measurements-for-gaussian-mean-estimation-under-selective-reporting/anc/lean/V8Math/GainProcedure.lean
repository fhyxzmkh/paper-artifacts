import V8Math.GainRows

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Classical

variable {n k j : ℕ}

theorem GainRule.pair_meas (d : GainRule) {Ω : Type} [MeasurableSpace Ω] {t s v : Ω → ℝ}
    (ht : Measurable t) (hs : Measurable s) (hv : Measurable v) :
    Measurable (fun w => d.decodePair (t w) (s w) (v w)) := by
  have hu : Measurable (fun w => centeredPair (t w) (s w)) :=
    (hs.sub (ht.const_mul 2)).div_const _
  exact Measurable.ite (hu d.ms) ((d.mg.comp (hv.sub ht)).add (d.mg.comp ((hs.sub hv).sub ht)))
    ((gainMean_meas.comp hu).add (d.mg.comp (hv.sub ht)))

theorem GainRule.decode_meas (d : GainRule) (n k j : ℕ) (ε : ℝ) :
    Measurable (fun z : (GainSlot k j → ℝ) × (GainSlot k j → ℝ) => d.decode n ε z.1 z.2) := by
  have hm : Measurable (fun z : (GainSlot k j → ℝ) × (GainSlot k j → ℝ) => gainInitialMean n z.1) :=
    (gainInitialMean_meas n k j).comp measurable_fst
  have h₁ (i : Fin k) : Measurable (fun z : (GainSlot k j → ℝ) × (GainSlot k j → ℝ) =>
      d.decodePair (gainInitialMean n z.1) (gainTotalPair z.1 i) (z.2 (.inr i))) :=
    d.pair_meas hm ((gainTotalPair_meas j i).comp measurable_fst)
      ((measurable_pi_apply _).comp measurable_snd)
  have h₂ (i : Fin j) : Measurable (fun z : (GainSlot k j → ℝ) × (GainSlot k j → ℝ) =>
      d.score (z.1 (.inl (some (.inr i)))-gainInitialMean n z.1)) :=
    d.mg.comp (((measurable_pi_apply _).comp measurable_fst).sub hm)
  exact hm.add (((Finset.measurable_sum Finset.univ (fun i _ => h₁ i)).add
    (Finset.measurable_sum Finset.univ (fun i _ => h₂ i))).const_mul (capBiasUnit*ε^2))

def GainRule.plan (d : GainRule) (n k j : ℕ) (ε : ℝ) (S : Type) [MeasurableSpace S] :
    LinearPlan (GainSite n k j) (GainSlot k j) S where
  first := fun _ => gainInitial n k j
  next := fun z => d.second n z.2
  decode := fun z => d.decode n ε z.2.1 z.2.2
  mfirst := fun _ _ => measurable_const
  mnext := fun l i => (d.second_meas n l i).comp measurable_snd
  mdecode := (d.decode_meas n k j ε).comp measurable_snd
  budget := by
    intro _ l
    cases l with
    | inl _ => exact Or.inr fun _ => rfl
    | inr _ => exact Or.inl rfl

theorem GainRule.subsets (d : GainRule) (n k j : ℕ) (ε : ℝ) (S : Type) [MeasurableSpace S] :
    SubsetPlan (d.plan n k j ε S) := by
  intro s a l z
  have hu (w : GainSite n k j) : unitRow w z = 0 ∨ unitRow w z = 1 := by
    unfold unitRow;split <;> simp
  rcases l with l|i
  · rcases l with _|i
    · cases z <;> simp [GainRule.plan,gainInitial,gainPilotRow,GainRule.second]
    rcases i with i|i
    · simp only [GainRule.plan,gainInitial,GainRule.second,Pi.add_apply,Pi.zero_apply,unitRow]
      have h : gainMember n j i 0 ≠ gainMember n j i 1 := by simp [gainMember]
      split_ifs <;> grind
    · exact ⟨hu _,Or.inl rfl⟩
  · refine ⟨Or.inl rfl,?_⟩
    simp only [GainRule.plan,GainRule.second]
    split <;> exact hu _

end
end V8.RealModel
