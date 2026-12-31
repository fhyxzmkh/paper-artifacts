import Readout12.GroupMoment
import Readout12.Range
import Readout12.ConditionalRead
import Readout12.GoodEventBasic
import Readout12.Protocol

open MeasureTheory ProbabilityTheory Real Set
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

namespace V8.RealModel.Readout12
noncomputable section

def terminalAverage (x : Sample) (d : GroupCoins) : ℝ :=
  avg (fun j => roundedWeights x d j * signedGroupTotal x j)

def pilotCoefficient (x : Sample) (d : GroupCoins) : ℝ :=
  1 - gain * √2 * avg (roundedWeights x d)

def pilotStage (x : Sample) (μ : ℝ) (s : GroupCoins × ℝ) : ℝ :=
  groupStage x μ s.1 + pilotCoefficient x s.1 *
    roundingError smallHalfRange (signedSamplePilot x) s.2

def finalStage (x : Sample) (μ : ℝ) (s : ReadoutCoins groupCount) : ℝ :=
  pilotStage x μ s.1 + gain * roundingError smallHalfRange (terminalAverage x s.1.1) s.2

private theorem mean_meas {X : Type} [MeasurableSpace X] {k : ℕ} {f : Fin k → X → ℝ}
    (hf : ∀ j, Measurable (f j)) :
    Measurable (fun u => (∑ j, f j u) / (k : ℝ)) :=
  (Finset.measurable_sum _ fun j _ => hf j).div_const _

theorem terminalAverage_meas (x : Sample) : Measurable (terminalAverage x) :=
  mean_meas (fun j => (roundedWeights_meas x j).mul_const (signedGroupTotal x j))

theorem pilotCoefficient_meas (x : Sample) : Measurable (pilotCoefficient x) := by
  have h : Measurable (fun d => avg (roundedWeights x d)) :=
    mean_meas (roundedWeights_meas x)
  exact (h.const_mul (gain * √2)).const_sub _

private theorem measurable_stage {X : Type} [MeasurableSpace X] {f c : X → ℝ} {e : ℝ → ℝ}
    (hf : Measurable f) (hc : Measurable c) (he : Measurable e) :
    Measurable (fun p : X × ℝ => f p.1 + c p.1 * e p.2) :=
  (hf.comp measurable_fst).add ((hc.comp measurable_fst).mul (he.comp measurable_snd))

theorem pilotStage_meas (x : Sample) (μ : ℝ) : Measurable (pilotStage x μ) := by
  have hround : Measurable (roundingError smallHalfRange (signedSamplePilot x)) :=
    (quantize_at_meas smallHalfRange (signedSamplePilot x)).sub_const _
  exact measurable_stage (groupStage_meas x μ) (pilotCoefficient_meas x) hround

private theorem read_in_range {a : ℝ} (ha : |a| < 0.97) :
    a ∈ Icc (-smallHalfRange) smallHalfRange :=
  abs_le.mp (ha.le.trans (by norm_num [smallHalfRange]))

-- The naming linter exhausts its reduction depth on these finite-sum binders.
set_option linter.constructorNameAsVariable false in
private theorem rounding_vector_bounds (w W U : Fin groupCount → ℝ) (μ : ℝ)
    (hμ : |μ| ≤ 1) (hmean : |avg w| ≤ 0.12)
    (hsq : avg (fun j => w j ^ 2) ∈ Icc 0.09 0.31)
    (hd : ∀ j, |W j - w j| ≤ 0.004)
    (hz : avg (fun j => (U j - √2 * μ)^2) ≤ 2) :
    213 < ∑ j, W j ^ 2 ∧
      avg (fun j => W j * U j) ∈ Icc (-smallHalfRange) smallHalfRange ∧
      |1 - gain * √2 * avg W| ≤ 1.08 := by
  obtain ⟨hMean, _, hRms, ht⟩ := @rounded_weight_bounds w W hmean hsq.1 hsq.2 hd
  have ha : |avg (fun j => W j * U j)| < 0.97 := by
    with_reducible exact @terminal_average_bound U W μ hμ hMean hRms hz
  have hrange : avg (fun j => W j * U j) ∈ Icc (-smallHalfRange) smallHalfRange := by
    with_reducible exact @read_in_range (avg (fun j => W j * U j)) ha
  with_reducible exact ⟨ht, hrange,
    pilot_noise_coefficient_bound hMean⟩

private theorem good_ranges_from_scalars (P μ ν : ℝ) (D U : Fin groupCount → ℝ)
    (hμ : μ ∈ Icc (-1 : ℝ) 1) (hν : |ν - μ| ≤ 0.012) (hP : |P - ν| ≤ 0.03)
    (hD : ∀ j, |D j| ≤ 8) (hwmean : |avg (fun j => readoutWeight (D j))| ≤ 0.12)
    (hwsq : avg (fun j => readoutWeight (D j) ^ 2) ∈ Icc 0.09 0.31)
    (hz : avg (fun j => (U j - √2 * μ)^2) ≤ 2) :
    let W := fun (d : GroupCoins) (j : Fin groupCount) =>
      readoutWeight (quantize contrastHalfRange (D j) (d j))
    P ∈ Icc (-smallHalfRange) smallHalfRange ∧
      (∀ j, D j ∈ Icc (-contrastHalfRange) contrastHalfRange) ∧
      rms (fun j => U j - √2 * P) ≤ 1.5 ∧
      ∀ d : GroupCoins,
        213 < ∑ j, W d j ^ 2 ∧
        avg (fun j => W d j * U j) ∈ Icc (-smallHalfRange) smallHalfRange ∧
        |1 - gain * √2 * avg (W d)| ≤ 1.08 := by
  intro W
  have hμ' := abs_le.mpr hμ
  have hp : |P - μ| ≤ 0.042 := by
    calc
      _ = |(P - ν) + (ν - μ)| := congrArg (fun a : ℝ => |a|) (by ring)
      _ ≤ |P - ν| + |ν - μ| := abs_add_le _ _
      _ ≤ 0.042 := by linarith only [hP,hν]
  have hpb : |P| ≤ smallHalfRange := by
    unfold smallHalfRange
    calc
      _ = |(P - μ) + μ| := by rw [sub_add_cancel]
      _ ≤ |P - μ| + |μ| := abs_add_le _ _
      _ ≤ 1.05 := by linarith only [hp,hμ']
  have hd (j : Fin groupCount) :
      D j ∈ Icc (-contrastHalfRange) contrastHalfRange := abs_le.mp (hD j)
  have hr : rms (fun j => U j - √2 * P) ≤ 1.5 := (residual_rms_bound hp hz).le
  refine ⟨abs_le.mp hpb, hd, hr, ?_⟩
  intro d
  have hw (j : Fin groupCount) : |W d j - readoutWeight (D j)| ≤ 0.004 := by
    change |readoutWeight (quantize contrastHalfRange (D j) (d j)) - readoutWeight (D j)| ≤ _
    have he := quantize_error (by norm_num [contrastHalfRange]) (hd j) (d j)
    exact (readoutWeight_lipschitz _ _).trans (he.trans (by norm_num [gridStep,contrastHalfRange]))
  exact rounding_vector_bounds (fun j => readoutWeight (D j)) (W d) U μ hμ' hwmean hwsq hw hz

theorem good_readout_ranges {x : Sample} {μ ν : ℝ} (hμ : μ ∈ Icc (-1 : ℝ) 1)
    (hν : |ν - μ| ≤ 0.012) (hg : readoutGood ν μ x) :
    signedSamplePilot x ∈ Icc (-smallHalfRange) smallHalfRange ∧
      (∀ j, signedGroupContrast x j ∈ Icc (-contrastHalfRange) contrastHalfRange) ∧
      rms (residualVector x) ≤ 1.5 ∧
      ∀ d : GroupCoins,
        213 < ∑ j, roundedWeights x d j ^ 2 ∧
        terminalAverage x d ∈ Icc (-smallHalfRange) smallHalfRange ∧
        |pilotCoefficient x d| ≤ 1.08 := by
  obtain ⟨hP, hD, hwmean, hwsq, hz⟩ := hg
  exact good_ranges_from_scalars (signedSamplePilot x) μ ν (signedGroupContrast x)
    (signedGroupTotal x) hμ hν hP hD hwmean hwsq hz

theorem groupStage_exact (x : Sample) (μ : ℝ) (d : GroupCoins) :
    groupStage x μ d = signedSamplePilot x - μ +
      gain * (terminalAverage x d - √2 * signedSamplePilot x * avg (roundedWeights x d)) := by
  have hm : avg (fun j => signedSampleWeight x j * residualVector x j) +
      avg (fun j => (roundedWeights x d j - signedSampleWeight x j) * residualVector x j) =
      terminalAverage x d - √2 * signedSamplePilot x * avg (roundedWeights x d) := by
    rw [← avg_add]
    unfold terminalAverage
    rw [← avg_scale, ← avg_sub]
    apply congrArg avg
    funext j
    unfold residualVector
    ring
  rw [groupStage_eq_average, ideal_formula]
  change signedSamplePilot x + gain * avg (fun j => signedSampleWeight x j * residualVector x j)
      - μ + gain * avg (fun j => (roundedWeights x d j - signedSampleWeight x j) * residualVector x j) = _
  linear_combination gain * hm

theorem active_analog_eq_finalStage (x : Sample) (μ : ℝ) (s : ReadoutCoins groupCount)
    (h : 213 ≤ ∑ j, roundedWeights x s.1.1 j ^ 2) :
    readoutAnalogOutput gain s x - μ = finalStage x μ s := by
  unfold readoutAnalogOutput
  have he : 213 ≤ signedWeightEnergy (readoutContrast s x) := h
  dsimp only
  rw [ite_eq_left he]
  unfold finalStage pilotStage
  rw [groupStage_exact]
  change
    quantize smallHalfRange (signedSamplePilot x) s.1.2 +
        gain * (quantize smallHalfRange (terminalAverage x s.1.1) s.2 -
          √2 * quantize smallHalfRange (signedSamplePilot x) s.1.2 * avg (roundedWeights x s.1.1)) - μ =
      _
  unfold pilotCoefficient roundingError
  ring

private theorem clip_active_sq_le (μ A B E : ℝ)
    (hμ : μ ∈ Icc (-1 : ℝ) 1) (ht : 213 < E) (h : 213 ≤ E → A - μ = B) :
    (clipLocation A - μ)^2 ≤ B^2 :=
  (clipLocation_sq hμ A).trans_eq (congrArg (fun t : ℝ => t^2) (h ht.le))

-- The same naming check expands the concrete group and sample indices here.
set_option linter.constructorNameAsVariable false in
theorem good_conditional_mse {x : Sample} {μ ν : ℝ} (hμ : μ ∈ Icc (-1 : ℝ) 1)
    (hν : |ν - μ| ≤ 0.012) (hg : readoutGood ν μ x) :
    (∫ s, (clipLocation (readoutAnalogOutput gain s x) - μ)^2 ∂readoutCoinLaw groupCount) ≤
      (ideal x - μ)^2 + 2 * |ideal x - μ| * biasBound + addedVariance + biasBound^2 := by
  obtain ⟨hp, hd, hc, hall⟩ := good_readout_ranges hμ hν hg
  obtain ⟨iD, hD⟩ := group_stage_mse x μ hd hc
  have hsmall : 0 < smallHalfRange := by norm_num [smallHalfRange]
  have hn : 0 < pilotCount := by norm_num [pilotCount, sampleSize, groupCount]
  obtain ⟨iP, hP⟩ := conditional_read_mse (P := groupCoinLaw) (x := fun _ => signedSamplePilot x)
    (c := pilotCoefficient x)
    (C := 1.08) (r := smallHalfRange)
    (groupStage_meas x μ) measurable_const (pilotCoefficient_meas x)
    iD hsmall (by norm_num) (fun _ => hp) (fun d => (hall d).2.2)
  obtain ⟨iA, hA⟩ := conditional_read_mse (C := 0.42) (r := smallHalfRange)
    (P := groupCoinLaw.prod unitNoise) (x := fun s : GroupCoins × ℝ => terminalAverage x s.1)
    (c := fun _ => gain) (pilotStage_meas x μ)
    ((terminalAverage_meas x).comp measurable_fst) measurable_const
    iP hsmall (by norm_num) (fun s => (hall s.1).2.1)
    (fun _ => (abs_of_nonneg gain_range.1).trans_le gain_range.2.le)
  have iClip : Integrable (fun s => (clipLocation (readoutAnalogOutput gain s x) - μ)^2)
      (readoutCoinLaw groupCount) := by
    have mPair : Measurable (fun s : ReadoutCoins groupCount => (s,x)) :=
      measurable_id.prodMk (measurable_const (a := x))
    have hm : Measurable (fun s : ReadoutCoins groupCount =>
        clipLocation (readoutAnalogOutput gain s x) - μ) :=
      ((readoutOutput_meas (k := groupCount) hn gain).comp mPair).sub_const μ
    apply (integrable_const (4 : ℝ)).mono' (hm.pow_const (2 : ℕ)).aestronglyMeasurable
    exact ae_of_all _ fun s => by
      have hclip := clipLocation_mem (readoutAnalogOutput gain s x)
      have he : |clipLocation (readoutAnalogOutput gain s x) - μ| ≤ 2 := by
        apply abs_le.mpr
        constructor <;> linarith only [hμ.1,hμ.2,hclip.1,hclip.2]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs, show (2 : ℝ)^2 = 4 by norm_num] using
        pow_le_pow_left₀ (abs_nonneg _) he 2
  have iFinal : Integrable (fun s : ReadoutCoins groupCount => finalStage x μ s ^ 2)
      (readoutCoinLaw groupCount) := iA
  refine (integral_mono iClip iFinal (fun s => ?_)).trans ?_
  · let E : ℝ := ∑ j, roundedWeights x s.1.1 j ^ 2
    let A := readoutAnalogOutput gain s x
    let B := finalStage x μ s
    have hgate := hall s.1.1
    have ht : 213 < E := by with_reducible exact hgate.1
    have hActive : 213 ≤ E → A - μ = B := active_analog_eq_finalStage x μ s
    change (clipLocation A - μ)^2 ≤ B^2
    with_reducible exact clip_active_sq_le μ A B E hμ ht hActive
  · change (∫ s, finalStage x μ s ^ 2 ∂readoutCoinLaw groupCount) ≤ _
    change (∫ s, finalStage x μ s ^ 2 ∂readoutCoinLaw groupCount) ≤
      (∫ s, pilotStage x μ s ^ 2 ∂groupCoinLaw.prod unitNoise) + 0.42^2 * smallVariance at hA
    change (∫ s, pilotStage x μ s ^ 2 ∂groupCoinLaw.prod unitNoise) ≤
      (∫ s, groupStage x μ s ^ 2 ∂groupCoinLaw) + 1.08^2 * smallVariance at hP
    unfold addedVariance
    linarith only [hA,hP,hD]

end
end V8.RealModel.Readout12
