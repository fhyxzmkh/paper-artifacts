import V8Math.ScreenReportExtraction
import V8Math.WorstOpeningFormula
import V8Math.OrderBinomial

open MeasureTheory Set
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 950000

namespace V8.RealModel.ScreenReadPlan
noncomputable section

variable {N m : ℕ} (c : ScreenReadPlan N m)

def openingBit (t : ℝ) (xy : ℝ × ℝ) : Bool :=
  if t < |xy.1-xy.2| then true else false

private theorem openingBit_meas (t : ℝ) : Measurable (openingBit t) :=
  Measurable.ite (measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd))) measurable_const measurable_const

def openingBitLaw (t : ℝ) (P : Measure ℝ) : Measure Bool :=
  (P.prod P).map (openingBit t)

instance openingBitLaw_prob (t : ℝ) (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (openingBitLaw t P) :=
  (Measure.isProbabilityMeasure_map_iff (openingBit_meas t).aemeasurable).mpr inferInstance

theorem openingBit_probability (t : ℝ) (P : Measure ℝ) [IsProbabilityMeasure P] :
    (openingBitLaw t P).real {true} = WorstOpening.openingProbability t P := by
  have he : openingBit t ⁻¹' {true} = WorstOpening.openEvent t := by
    ext xy
    simp [openingBit]
  simp only [Measure.real_def, openingBitLaw,
    Measure.map_apply (openingBit_meas t) (measurableSet_singleton _), he, WorstOpening.openingProbability]

theorem openingProbability_range (t : ℝ) (P : Measure ℝ) [IsProbabilityMeasure P] :
    WorstOpening.openingProbability t P ∈ Icc (0:ℝ) 1 :=
  ⟨measureReal_nonneg,(measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩

private def uniformOpeningBit (p : ℝ) (u : ℝ) : Bool :=
  if u < p then true else false

private theorem uniformOpeningBit_meas (p : ℝ) : Measurable (uniformOpeningBit p) :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const

private theorem uniformOpeningBit_law (t : ℝ) (P : Measure ℝ) [IsProbabilityMeasure P] :
    MeasurePreserving (uniformOpeningBit (WorstOpening.openingProbability t P))
      uniformCoin (openingBitLaw t P) := by
  let p := WorstOpening.openingProbability t P
  have hm := uniformOpeningBit_meas p
  refine ⟨hm, ?_⟩
  have : IsProbabilityMeasure (uniformCoin.map (uniformOpeningBit p)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have ht : (uniformCoin.map (uniformOpeningBit p)).real {true} =
      (openingBitLaw t P).real {true} := by
    have he : uniformOpeningBit p ⁻¹' {true} = Iio p := by
      ext u
      simp [uniformOpeningBit]
    calc
      (uniformCoin.map (uniformOpeningBit p)).real {true} = uniformCoin.real (Iio p) := by
        simp only [Measure.real_def, Measure.map_apply hm (measurableSet_singleton _), he]
      _ = p := Ranks.coin_prob (openingProbability_range t P)
      _ = _ := (openingBit_probability t P).symm
  have ht' : uniformCoin.map (uniformOpeningBit p) {true} = openingBitLaw t P {true} := by
    have h := congrArg ENNReal.ofReal ht
    simpa only [Measure.real_def,
      ENNReal.ofReal_toReal (measure_ne_top (uniformCoin.map (uniformOpeningBit p)) {true}),
      ENNReal.ofReal_toReal (measure_ne_top (openingBitLaw t P) {true})] using h
  have he : ({true} : Set Bool)ᶜ = {false} := by
    ext b
    cases b <;> simp
  apply Measure.ext_of_singleton
  intro b
  cases b
  · rw [← he, measure_compl (measurableSet_singleton _)
      (measure_ne_top _ _), measure_compl (measurableSet_singleton _)
      (measure_ne_top _ _), measure_univ, measure_univ, ht']
  · exact ht'

theorem record_qualified_eq_openingBit {S : Type} [MeasurableSpace S] (w : S × Reports N) (i : Fin c.pairs) :
    c.qualified (c.record w) i = openingBit c.threshold (c.pairReports w.2 i) := by
  change (if c.threshold < |c.diffs (c.record w) i| then true else false) =
    openingBit c.threshold (c.pairReports w.2 i)
  rw [openingBit, pairReports, c.record_diff w i]

def rawOpeningTally {n : ℕ} (t : ℝ) (x : Fin n → ℝ × ℝ) : ℕ :=
  ∑ i, if t < |(x i).1-(x i).2| then 1 else 0

private theorem slotCount_eq_sum {n : ℕ} (b : SlotMask n) :
    slotCount b = ∑ i, if b i = true then (1:ℕ) else 0 := by
  change Fintype.card {i // b i = true} = _
  rw [Fintype.card_subtype, Finset.card_filter]

theorem record_openingCount_eq_tally {S : Type} [MeasurableSpace S] (w : S × Reports N) :
    c.openingCount (c.record w) = rawOpeningTally c.threshold (c.pairReports w.2) := by
  rw [openingCount, slotCount_eq_sum, rawOpeningTally]
  apply Finset.sum_congr rfl
  intro i _
  rw [c.record_qualified_eq_openingBit w i, openingBit]
  by_cases hi : c.threshold < |(c.pairReports w.2 i).1-(c.pairReports w.2 i).2| <;> simp [hi]

theorem rawOpeningTally_meas {n : ℕ} (t : ℝ) :
    Measurable (rawOpeningTally (n := n) t) := by
  unfold rawOpeningTally
  apply Finset.measurable_sum _
  intro i _
  have h : Measurable (fun x : Fin n → ℝ × ℝ => |(x i).1-(x i).2|) :=
    (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).comp
      (measurable_pi_apply i)
  exact Measurable.ite (measurableSet_lt measurable_const h) measurable_const measurable_const

/-- Law of the actual tally, expressed directly on the independent extracted pairs. -/
theorem openingCount_real_eq_tally {S : Type} [MeasurableSpace S] (seed : Measure S)
    [IsProbabilityMeasure seed] (P : Measure ℝ) [IsProbabilityMeasure P] (A : Set ℕ) :
    (seed.prod (copies P N)).real {w | c.openingCount (c.record w) ∈ A} =
      (c.pairReportLaw P).real {x | rawOpeningTally c.threshold x ∈ A} := by
  let E : Set (Fin c.pairs → ℝ × ℝ) := rawOpeningTally c.threshold ⁻¹' A
  have hE : MeasurableSet E := rawOpeningTally_meas c.threshold (Set.to_countable A).measurableSet
  have h := (c.pairReports_law P).comp (measurePreserving_snd (μ := seed) (ν := copies P N))
  have he : {w : S × Reports N | c.openingCount (c.record w) ∈ A} =
      (fun w : S × Reports N => c.pairReports w.2) ⁻¹' E := by
    ext w
    change c.openingCount (c.record w) ∈ A ↔ rawOpeningTally c.threshold (c.pairReports w.2) ∈ A
    rw [c.record_openingCount_eq_tally w]
  rw [he]
  exact h.measureReal_preimage hE.nullMeasurableSet

/-- The actual qualification decisions are independent with the exact pair opening law. -/
theorem record_qualified_law {S : Type} [MeasurableSpace S] (seed : Measure S)
    [IsProbabilityMeasure seed] (P : Measure ℝ) [IsProbabilityMeasure P] :
    MeasurePreserving (fun w : S × Reports N => c.qualified (c.record w)) (seed.prod (copies P N))
      (copies (openingBitLaw c.threshold P) c.pairs) := by
  have hbit := measurePreserving_pi (fun _ : Fin c.pairs => P.prod P)
    (fun _ => openingBitLaw c.threshold P) (f := fun _ => openingBit c.threshold)
    (fun _ => ⟨openingBit_meas c.threshold, rfl⟩)
  have h := hbit.comp ((c.pairReports_law P).comp
    (measurePreserving_snd (μ := seed) (ν := copies P N)))
  have he : (fun w : S × Reports N => c.qualified (c.record w)) =
      fun w i => openingBit c.threshold (c.pairReports w.2 i) := by
    funext w i
    exact c.record_qualified_eq_openingBit w i
  rw [he]
  exact h

/-- The actual opening count and the uniform-coin count have the same event probabilities. -/
theorem openingCount_chance {S : Type} [MeasurableSpace S] (seed : Measure S)
    [IsProbabilityMeasure seed] (P : Measure ℝ) [IsProbabilityMeasure P] (A : Set ℕ) :
    (seed.prod (copies P N)).real {w | c.openingCount (c.record w) ∈ A} =
      Ranks.chance c.pairs A (WorstOpening.openingProbability c.threshold P) := by
  let p := WorstOpening.openingProbability c.threshold P
  let E : Set (SlotMask c.pairs) := slotCount ⁻¹' A
  have hE : MeasurableSet E :=
    (measurable_of_countable (slotCount : SlotMask c.pairs → ℕ)) (Set.to_countable A).measurableSet
  have hcoin := measurePreserving_pi (fun _ : Fin c.pairs => uniformCoin)
    (fun _ => openingBitLaw c.threshold P) (f := fun _ => uniformOpeningBit p)
    (fun _ => uniformOpeningBit_law c.threshold P)
  have he : (fun y : Reports c.pairs => fun i => uniformOpeningBit p (y i)) ⁻¹' E =
      Ranks.event c.pairs A p := by
    ext y
    change slotCount (fun i : Fin c.pairs => uniformOpeningBit p (y i)) ∈ A ↔
      Ranks.below y p ∈ A
    have hn : slotCount (fun i : Fin c.pairs => uniformOpeningBit p (y i)) = Ranks.below y p := by
      rw [slotCount_eq_sum, Ranks.below]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : y i < p <;> simp [uniformOpeningBit, hi]
    rw [hn]
  calc
    _ = (copies (openingBitLaw c.threshold P) c.pairs).real E :=
      (c.record_qualified_law seed P).measureReal_preimage hE.nullMeasurableSet
    _ = (uniformSample c.pairs).real
        ((fun y : Reports c.pairs => fun i => uniformOpeningBit p (y i)) ⁻¹' E) :=
      (hcoin.measureReal_preimage hE.nullMeasurableSet).symm
    _ = _ := by rw [he, Ranks.chance]

theorem openingCount_mass {S : Type} [MeasurableSpace S] (seed : Measure S)
    [IsProbabilityMeasure seed] (P : Measure ℝ) [IsProbabilityMeasure P] (j : ℕ) :
    (seed.prod (copies P N)).real {w | c.openingCount (c.record w) = j} =
      Ranks.binWeight c.pairs j (WorstOpening.openingProbability c.threshold P) := by
  change (seed.prod (copies P N)).real {w | c.openingCount (c.record w) ∈ ({j} : Set ℕ)} = _
  rw [c.openingCount_chance seed P, Ranks.chance_eq (openingProbability_range c.threshold P)]

end
end V8.RealModel.ScreenReadPlan
