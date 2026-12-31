import V8Math.ThresholdScale

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Classical

def eventRule (E : Set ℝ) (hE : MeasurableSet E) : Encoder where
  f x := if x ∈ E then 1 else 0
  meas := Measurable.ite hE measurable_const measurable_const
  valid x := by split <;> norm_num

def eventCount {n : ℕ} (E : Set ℝ) (_hE : MeasurableSet E) (x : Reports n) :=
  ∑ i, if x i ∈ E then 1 else (0:ℕ)

theorem event_identity {n : ℕ} (E : Set ℝ) (hE : MeasurableSet E)
    (z : Reports n × Reports n) :
    hits (coinScores (eventRule E hE)) 0 z = eventCount E hE z.1 := by
  apply Finset.sum_congr rfl
  intro i _
  have hc := coin_mem (z.2 i)
  by_cases h : z.1 i ∈ E
  · simp [coinScores,eventRule,h,sub_pos.mpr hc.2]
  · simp [coinScores,eventRule,h,not_lt.mpr hc.1]

def eventLosses (n : ℕ) (ε : ℝ) (E : Set ℝ) (hE : MeasurableSet E) (d : ℕ → ℝ) : Set ℝ :=
  {r | ∃ μ ∈ Icc (-1:ℝ) 1, ∃ P : Measure ℝ, InBand μ ε P ∧
    r = ∫ y, (d (eventCount E hE y)-μ)^2 ∂copies P n}

theorem coin_event_losses (n : ℕ) (ε : ℝ) (E : Set ℝ) (hE : MeasurableSet E) (d : ℕ → ℝ) :
    coinLosses n ε (eventRule E hE) d = eventLosses n ε E hE d := by
  have he (μ : ℝ) (P : Measure ℝ) (hp : InBand μ ε P) :
      (∫ z, (d (hits (coinScores (eventRule E hE)) 0 z)-μ)^2 ∂privateLaw n P) =
        ∫ y, (d (eventCount E hE y)-μ)^2 ∂copies P n := by
    let _ := hp.1
    simp_rw [event_identity]
    unfold privateLaw
    rw [integral_fun_fst (fun y => (d (eventCount E hE y)-μ)^2),probReal_univ,one_smul]
  ext r
  constructor
  · rintro ⟨μ,hμ,P,hp,h⟩
    exact ⟨μ,hμ,P,hp,h.trans (he μ P hp)⟩
  · rintro ⟨μ,hμ,P,hp,h⟩
    exact ⟨μ,hμ,P,hp,h.trans (he μ P hp).symm⟩

def eventMinimax (n : ℕ) (ε : ℝ) :=
  sInf {r | ∃ (E : Set ℝ) (hE : MeasurableSet E) (d : ℕ → ℝ), r = sSup (eventLosses n ε E hE d)}

def thresholdMinimax (n : ℕ) (ε : ℝ) := sInf (range (countRisk n ε))

theorem private_le_event (n : ℕ) (ε : ℝ) : privateRisk n ε ≤ eventMinimax n ε := by
  have lb : BddBelow (range (fun a : Encoder × (ℕ → ℝ) => sSup (coinLosses n ε a.1 a.2))) := by
    refine ⟨0,?_⟩
    rintro _ ⟨a,rfl⟩
    apply Real.sSup_nonneg
    rintro _ ⟨μ,_,p,_,rfl⟩
    exact integral_nonneg fun _ => sq_nonneg _
  refine le_csInf ⟨_,univ,MeasurableSet.univ,fun _ => 0,rfl⟩ ?_
  rintro _ ⟨E,hE,d,rfl⟩
  rw [← coin_event_losses]
  exact csInf_le lb (mem_range_self (eventRule E hE,d))

theorem event_le_threshold (n : ℕ) (ε : ℝ) : eventMinimax n ε ≤ thresholdMinimax n ε := by
  have lb : BddBelow {r | ∃ (E : Set ℝ) (hE : MeasurableSet E) (d : ℕ → ℝ),
      r = sSup (eventLosses n ε E hE d)} := by
    refine ⟨0,?_⟩
    rintro _ ⟨_,_,_,rfl⟩
    apply Real.sSup_nonneg
    rintro _ ⟨μ,_,p,_,rfl⟩
    exact integral_nonneg fun _ => sq_nonneg _
  refine le_csInf (range_nonempty _) ?_
  rintro _ ⟨t,rfl⟩
  refine le_csInf (range_nonempty _) ?_
  rintro _ ⟨d,rfl⟩
  refine csInf_le lb ⟨Ioi t,measurableSet_Ioi,d,?_⟩
  change sSup (iidLosses n ε t d) = _
  simp [iidLosses,eventLosses,eventCount,hits,copies]

theorem threshold_le (n : ℕ) (ε t : ℝ) : thresholdMinimax n ε ≤ countRisk n ε t := by
  have hb : BddBelow (range (countRisk n ε)) := by
    refine ⟨privateRisk n ε,?_⟩
    rintro _ ⟨t,rfl⟩
    exact private_le_count _ _ _
  exact csInf_le hb (mem_range_self t)

end
end V8.RealModel
