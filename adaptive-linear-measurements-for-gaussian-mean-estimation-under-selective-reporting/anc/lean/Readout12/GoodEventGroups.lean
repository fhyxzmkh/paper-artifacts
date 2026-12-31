import Readout12.GoodEventConcentration
import Readout12.GoodEventNumbers
import Readout12.Weight
import V8Math.SignedCenteredInput
import V8Math.ScoreTail

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace V8.RealModel.Readout12

noncomputable section

def readoutGroupWeight (x : Fin 4 → ℝ) : ℝ := readoutWeight (rowRead signedContrast4 x)

theorem readoutGroupWeight_meas : Measurable readoutGroupWeight :=
  readoutWeight_meas.comp (rowRead_meas signedContrast4)

theorem readout_measureReal_preimage {Ω Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ} {f : Ω → Γ} (hp : MeasurePreserving f P Q)
    {s : Set Γ} (hs : MeasurableSet s) : P.real (f ⁻¹' s) = Q.real s := by
  rw [Measure.real_def, ← Measure.map_apply hp.measurable hs, hp.map_eq, Measure.real_def]

private theorem readout_normal_contrast :
    standardG.real {z : ℝ | 8 < |z|} ≤ 2*phi 8/8 := by
  have he : {z : ℝ | 8 < |z|} = Ioi (8:ℝ) ∪ Iio (-8) := by
    ext z
    simp only [mem_ofPred_eq, abs_eq_max_neg, lt_max_iff, mem_union, mem_Ioi, mem_Iio]
    constructor <;> rintro (h|h) <;> first | exact Or.inl h | exact Or.inr (by linarith only [h])
  rw [he]
  have hp := measureReal_union_le (μ := standardG) (Ioi 8) (Iio (-8))
  rw [real_tail, sub_zero, standardG_lt, neg_neg] at hp
  exact hp.trans (by linarith only [mills 8])

theorem readout_group_contrast_tail {h : ℝ → ℝ} (hh : BandShape h) :
    (copies (SignedGroupLaw epsilon h) groupCount).real
      {z | ∃ j, 8 < |rowRead signedContrast4 (z j)|} ≤ readoutContrastTail := by
  have hε : epsilon ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num [epsilon]
  let _ := hh.prob hε
  let P := SignedGroupLaw epsilon h
  let S := {z : ℝ | 8 < |z|}
  let B := rowRead signedContrast4 ⁻¹' S
  have hS : MeasurableSet S := measurableSet_lt measurable_const
    (continuous_abs.measurable : Measurable (fun z : ℝ => |z|))
  have hB : MeasurableSet B := hS.preimage (rowRead_meas signedContrast4)
  let f : (Fin 4 → ℝ) → ℝ := B.indicator (fun _ => 1)
  have hf : Integrable f (gaussianRows (Fin 4)) := (integrable_const _).indicator hB
  have hnn : ∀ z, 0 ≤ f z := fun z => indicator_nonneg (fun _ _ => zero_le_one) z
  have h := (signed_group_expect_nonneg hh hε hf hnn).2
  have hI (Q : Measure (Fin 4 → ℝ)) [IsFiniteMeasure Q] : (∫ z, f z ∂Q) = Q.real B := by
    unfold f
    rw [integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]
  rw [hI, hI, readout_measureReal_preimage (signed_unit_read_reference signedContrast4_unit) hS] at h
  have hP : P.real B ≤ (1+epsilon)^4*(2*phi 8/8) :=
    h.trans (mul_le_mul_of_nonneg_left readout_normal_contrast (by positivity))
  let C (j : Fin groupCount) := (fun z : Fin groupCount → Fin 4 → ℝ => z j) ⁻¹' B
  have hC (j : Fin groupCount) :
      (copies P groupCount).real (C j) ≤ (1+epsilon)^4*(2*phi 8/8) := by
    change (copies P groupCount).real ((fun z : Fin groupCount → Fin 4 → ℝ => z j) ⁻¹' B) ≤ _
    rw [readout_measureReal_preimage (measurePreserving_eval (fun _ : Fin groupCount => P) j) hB]
    exact hP
  have hset : {z : Fin groupCount → Fin 4 → ℝ | ∃ j, 8 < |rowRead signedContrast4 (z j)|} =
      ⋃ j, C j := by ext z; simp [C,B,S]
  change (copies P groupCount).real _ ≤ _
  rw [hset]
  refine (measureReal_iUnion_fintype_le C).trans ?_
  calc
    _ ≤ ∑ _ : Fin groupCount, (1+epsilon)^4*(2*phi 8/8) :=
      Finset.sum_le_sum fun j _ => hC j
    _ = readoutContrastTail := by simp [readoutContrastTail, nsmul_eq_mul, mul_assoc]

theorem readout_group_weight_tails {h : ℝ → ℝ} (hh : BandShape h) {k : ℕ} (hk : 0 < k) :
    let Q := copies (SignedGroupLaw epsilon h) k
    Q.real {z | 0.12 < |signedAverage readoutGroupWeight z|} ≤ 2*exp (-2*(k:ℝ)*0.106^2/1.6^2) ∧
      Q.real {z | signedAverage (fun x => readoutGroupWeight x ^ 2) z < 0.09} ≤ exp (-2*(k:ℝ)*0.092^2/1.274^2) ∧
      Q.real {z | 0.31 < signedAverage (fun x => readoutGroupWeight x ^ 2) z} ≤ exp (-2*(k:ℝ)*0.10^2/1.274^2) := by
  intro Q
  have hε : epsilon ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num [epsilon]
  have hε' : epsilon ∈ Icc (0:ℝ) 0.015 := by constructor <;> norm_num [epsilon]
  let _ := hh.prob hε
  let _ : IsProbabilityMeasure Q := inferInstanceAs
    (IsProbabilityMeasure (copies (SignedGroupLaw epsilon h) k))
  let P := SignedGroupLaw epsilon h
  let m := ∫ x, readoutGroupWeight x ∂P
  let m₂ := ∫ x, readoutGroupWeight x ^ 2 ∂P
  have hw := signed_group_weight_bounds (d := 2) (p := 0.497) signedContrast4_unit
    (by constructor <;> norm_num) signed_weight_two_interval.2.le hh hε'
  have hm : |m| ≤ 0.014 := hw.1
  have hm₂ : m₂ ≤ 0.21 := hw.2.1
  have hlow : 0.182 < m₂ := signed_group_adaptive_weight_lower hh hε'
  have hRange (x : Fin 4 → ℝ) : readoutGroupWeight x ∈ Icc (-0.47) 1.13 :=
    readoutWeight_range _
  have hRange₂ (x : Fin 4 → ℝ) : readoutGroupWeight x ^ 2 ∈ Icc 0 1.274 :=
    ⟨sq_nonneg _,(readoutWeight_sq_lt _).le⟩
  have hupper := readout_average_upper (P := P) hk readoutGroupWeight_meas
    (d := 0.106) (by norm_num) hRange (by norm_num)
  have hlower := readout_average_lower (P := P) hk readoutGroupWeight_meas
    (d := 0.106) (by norm_num) hRange (by norm_num)
  rw [show (1.13:ℝ)- -0.47 = 1.6 by norm_num] at hupper hlower
  have hupper₂ := readout_average_upper (P := P) hk (readoutGroupWeight_meas.pow_const (2:ℕ))
    (d := 0.10) (by norm_num) hRange₂ (by norm_num)
  have hlower₂ := readout_average_lower (P := P) hk (readoutGroupWeight_meas.pow_const (2:ℕ))
    (d := 0.092) (by norm_num) hRange₂ (by norm_num)
  rw [sub_zero] at hupper₂ hlower₂
  have hu : {z : Fin k → Fin 4 → ℝ | 0.12 < signedAverage readoutGroupWeight z} ⊆
      {z | m + 0.106 ≤ signedAverage readoutGroupWeight z} := by
    intro z hz
    change m+0.106 ≤ signedAverage readoutGroupWeight z
    change 0.12 < signedAverage readoutGroupWeight z at hz
    linarith only [(abs_le.mp hm).2,hz]
  have hl : {z : Fin k → Fin 4 → ℝ | signedAverage readoutGroupWeight z < -0.12} ⊆
      {z | signedAverage readoutGroupWeight z ≤ m - 0.106} := by
    intro z hz
    change signedAverage readoutGroupWeight z ≤ m-0.106
    change signedAverage readoutGroupWeight z < -0.12 at hz
    linarith only [(abs_le.mp hm).1,hz]
  have he : {z : Fin k → Fin 4 → ℝ | 0.12 < |signedAverage readoutGroupWeight z|} =
      {z | 0.12 < signedAverage readoutGroupWeight z} ∪
      {z | signedAverage readoutGroupWeight z < -0.12} := by
    ext z
    simp only [mem_ofPred_eq, abs_eq_max_neg, lt_max_iff, mem_union]
    constructor <;> rintro (h|h) <;> first | exact Or.inl h | exact Or.inr (by linarith only [h])
  refine ⟨?_, ?_, ?_⟩
  · rw [he]
    refine (measureReal_union_le _ _).trans ?_
    have hU := (measureReal_mono (μ := Q) hu).trans hupper
    have hL := (measureReal_mono (μ := Q) hl).trans hlower
    exact (add_le_add hU hL).trans_eq (by ring)
  · have hset : {z : Fin k → Fin 4 → ℝ | signedAverage (fun x => readoutGroupWeight x^2) z < 0.09}
        ⊆ {z | signedAverage (fun x => readoutGroupWeight x^2) z ≤ m₂-0.092} := by
        intro z hz
        change signedAverage (fun x => readoutGroupWeight x^2) z ≤ m₂-0.092
        change signedAverage (fun x => readoutGroupWeight x^2) z < 0.09 at hz
        linarith only [hlow,hz]
    exact (measureReal_mono hset).trans hlower₂
  · have hset : {z : Fin k → Fin 4 → ℝ | 0.31 < signedAverage (fun x => readoutGroupWeight x^2) z}
        ⊆ {z | m₂+0.10 ≤ signedAverage (fun x => readoutGroupWeight x^2) z} := by
        intro z hz
        change m₂+0.10 ≤ signedAverage (fun x => readoutGroupWeight x^2) z
        change 0.31 < signedAverage (fun x => readoutGroupWeight x^2) z at hz
        linarith only [hm₂,hz]
    exact (measureReal_mono hset).trans hupper₂

end

end V8.RealModel.Readout12

