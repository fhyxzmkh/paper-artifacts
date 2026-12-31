import Readout12.GoodEventBasic
import Readout12.GoodEventGroups
import Readout12.GoodEventEnergy
import V8Math.SearchTails

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace V8.RealModel.Readout12

noncomputable section

private theorem pilot_bad_at {μ : ℝ} {P : Measure ℝ} (hP : InBand μ epsilon P)
    {n k : ℕ} (hn : 0 < n) :
    (listLaw (SignedSite n k) P).real {x | 0.03 < |signedSamplePilot x-(∫ y, y ∂P)|} ≤
      2*exp (-((n:ℝ)*0.03^2/9)) := by
  let _ := hP.1
  let ν := ∫ y, y ∂P
  let emb : Fin n ↪ SignedSite n k := Function.Embedding.inl
  let s : Finset (SignedSite n k) := Finset.univ.map emb
  have hs : s.card = n := by simp [s]
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have he (x : SignedSite n k → ℝ) :
      (∑ i ∈ s, (x i-ν)) = (n:ℝ)*(signedSamplePilot x-ν) := by
    unfold s
    rw [Finset.sum_map]
    change (∑ i : Fin n, (x (.inl i)-ν)) = _
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, signedSamplePilot]
    rw [mul_sub, mul_comm (n:ℝ) ((∑ i : Fin n, x (.inl i))/(n:ℝ)), div_mul_cancel₀ _ hnR.ne']
  have h := hP.centered_sum_abs_tail (show epsilon ∈ Icc (0:ℝ) (1/2) by constructor <;> norm_num [epsilon])
    s (w := (n:ℝ)*0.03) (by positivity)
  have hset : {x : SignedSite n k → ℝ | 0.03 < |signedSamplePilot x-ν|} ⊆
      {x | (n:ℝ)*0.03 ≤ |∑ i ∈ s, (x i-ν)|} := by
    intro x hx
    change 0.03 < |signedSamplePilot x-ν| at hx
    change (n:ℝ)*0.03 ≤ _
    rw [he, abs_mul, abs_of_nonneg hnR.le]
    exact mul_le_mul_of_nonneg_left hx.le hnR.le
  have hExp : -((n:ℝ)*0.03)^2/(9*(n:ℝ)) = -((n:ℝ)*0.03^2/9) := by
    field_simp [hnR.ne']
  rw [hs, hExp] at h
  exact (measureReal_mono hset).trans h

theorem readout_pilot_bad {μ : ℝ} {P : Measure ℝ} (hP : InBand μ epsilon P) :
    (sampleLaw P).real {x | 0.03 < |signedSamplePilot x-(∫ y, y ∂P)|} ≤ readoutPilotTail :=
  pilot_bad_at hP (n := pilotCount) (k := groupCount) (by norm_num [pilotCount, sampleSize, groupCount])

private def readoutCenteredGroups (μ : ℝ) (x : Sample) : Fin groupCount → Fin 4 → ℝ :=
  (signedInputs μ x).2

private theorem readout_centered_contrast (μ : ℝ) (x : Sample) (j : Fin groupCount) :
    rowRead signedContrast4 (readoutCenteredGroups μ x j) = signedGroupContrast x j := by
  change rowRead signedContrast4 (fun i => x (.inr (j,i))-μ) = _
  rw [signed_row_shift, signedContrast4_sum, mul_zero, sub_zero]
  rfl

private theorem readout_centered_weight (μ : ℝ) (x : Sample) (j : Fin groupCount) :
    readoutGroupWeight (readoutCenteredGroups μ x j) = signedSampleWeight x j := by
  rw [readoutGroupWeight, readout_centered_contrast]
  rfl

private theorem readout_centered_total (μ : ℝ) (x : Sample) (j : Fin groupCount) :
    rowRead signedTotal2 (readoutCenteredGroups μ x j) = signedGroupTotal x j-√2*μ := by
  change rowRead signedTotal2 (fun i => x (.inr (j,i))-μ) = _
  rw [signed_row_shift, signed_absolute_two_rows.2.2]
  unfold signedGroupTotal
  ring

private theorem good_components_complement (A B C D E F : Prop) :
    ¬(A ∧ B ∧ C ∧ (D ∧ E) ∧ F) ↔ ((((¬A ∨ ¬B) ∨ ¬C) ∨ ¬D) ∨ ¬E) ∨ ¬F := by
  tauto

/-- Uniform probability bound on the complement of the good event for the
actual independent reports from any admissible selection law. -/
theorem readout_good_failure {μ : ℝ} {P : Measure ℝ} (hP : InBand μ epsilon P) :
    (sampleLaw P).real {x | ¬ readoutGood (∫ y, y ∂P) μ x} < badBound := by
  let _ := hP.1
  have hε : epsilon ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num [epsilon]
  obtain ⟨h,hh,hm⟩ := hP.center_shape (by norm_num [epsilon]) hε.2
  let _ := hh.prob hε
  let T := sampleLaw P
  let Q := copies (SignedGroupLaw epsilon h) groupCount
  let g := readoutCenteredGroups μ
  let ν := ∫ y, y ∂P
  have hg : MeasurePreserving g T Q :=
    (measurePreserving_snd (μ := copies (shapeLaw epsilon h) pilotCount)).comp
      (signed_inputs_preserving hm pilotCount groupCount)
  let E₀ := {x : Sample | 0.03 < |signedSamplePilot x-ν|}
  let E₁ := {z : Fin groupCount → Fin 4 → ℝ | ∃ j, 8 < |rowRead signedContrast4 (z j)|}
  let E₂ := {z : Fin groupCount → Fin 4 → ℝ | 0.12 < |signedAverage readoutGroupWeight z|}
  let E₃ := {z : Fin groupCount → Fin 4 → ℝ | signedAverage (fun x => readoutGroupWeight x^2) z < 0.09}
  let E₄ := {z : Fin groupCount → Fin 4 → ℝ | 0.31 < signedAverage (fun x => readoutGroupWeight x^2) z}
  let E₅ := {z : Fin groupCount → Fin 4 → ℝ | 2 < signedAverage (fun x => rowRead signedTotal2 x ^ 2) z}
  have habs : Measurable (fun y : ℝ => |y|) := continuous_abs.measurable
  have mE₁ : MeasurableSet E₁ := by
    have he : E₁ = ⋃ j : Fin groupCount, {z : Fin groupCount → Fin 4 → ℝ |
      8 < |rowRead signedContrast4 (z j)|} := by
      ext z
      simp only [E₁, mem_ofPred_eq, mem_iUnion]
    rw [he]
    exact MeasurableSet.iUnion (fun j => measurableSet_lt measurable_const
      (habs.comp ((rowRead_meas signedContrast4).comp (measurable_pi_apply j))))
  have mE₂ : MeasurableSet E₂ :=
    measurableSet_lt measurable_const (habs.comp (signed_average_meas readoutGroupWeight_meas))
  have mE₃ : MeasurableSet E₃ :=
    measurableSet_lt (signed_average_meas (readoutGroupWeight_meas.pow_const (2:ℕ))) measurable_const
  have mE₄ : MeasurableSet E₄ :=
    measurableSet_lt measurable_const (signed_average_meas (readoutGroupWeight_meas.pow_const (2:ℕ)))
  have mE₅ : MeasurableSet E₅ := measurableSet_lt measurable_const
    (signed_average_meas ((rowRead_meas signedTotal2).pow_const (2:ℕ)))
  have hb₀ : T.real E₀ ≤ readoutPilotTail := readout_pilot_bad hP
  have hb₁ : T.real (g ⁻¹' E₁) ≤ readoutContrastTail := by
    rw [readout_measureReal_preimage hg mE₁]
    exact readout_group_contrast_tail hh
  obtain ⟨hw,hl,hu⟩ := readout_group_weight_tails hh (k := groupCount) (by norm_num [groupCount])
  have hb₂ : T.real (g ⁻¹' E₂) ≤ readoutWeightTail := by rw [readout_measureReal_preimage hg mE₂]; exact hw
  have hb₃ : T.real (g ⁻¹' E₃) ≤ readoutWeightLowTail := by rw [readout_measureReal_preimage hg mE₃]; exact hl
  have hb₄ : T.real (g ⁻¹' E₄) ≤ readoutWeightHighTail := by rw [readout_measureReal_preimage hg mE₄]; exact hu
  have hb₅ : T.real (g ⁻¹' E₅) ≤ readoutTotalTail := by
    rw [readout_measureReal_preimage hg mE₅]
    exact readout_group_energy_tail hh (by norm_num [groupCount])
  have he : {x : Sample | ¬readoutGood ν μ x} =
      E₀ ∪ (g ⁻¹' E₁) ∪ (g ⁻¹' E₂) ∪ (g ⁻¹' E₃) ∪ (g ⁻¹' E₄) ∪ (g ⁻¹' E₅) := by
    ext x
    simp only [readoutGood, E₀, E₁, E₂, E₃, E₄, E₅, g, mem_union, mem_preimage, mem_ofPred_eq,
      mem_Icc, signedAverage, avg,
      readout_centered_contrast, readout_centered_weight, readout_centered_total]
    rw [good_components_complement]
    simp only [not_le, not_forall]
  change T.real {x | ¬readoutGood ν μ x} < _
  rw [he]
  have hb₀₁ := (measureReal_union_le (μ := T) _ _).trans (add_le_add hb₀ hb₁)
  have hb₂' := (measureReal_union_le (μ := T) _ _).trans (add_le_add hb₀₁ hb₂)
  have hb₃' := (measureReal_union_le (μ := T) _ _).trans (add_le_add hb₂' hb₃)
  have hb₄' := (measureReal_union_le (μ := T) _ _).trans (add_le_add hb₃' hb₄)
  have hb₅' := (measureReal_union_le (μ := T) _ _).trans (add_le_add hb₄' hb₅)
  exact hb₅'.trans_lt readout_bad_bound_lt

end

end V8.RealModel.Readout12
