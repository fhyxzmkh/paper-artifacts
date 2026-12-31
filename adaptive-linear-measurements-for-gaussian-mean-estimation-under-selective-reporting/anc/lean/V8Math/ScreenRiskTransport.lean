import V8Math.ScreenPaddedRisk
import V8Math.ScreenRawLabelledTally

open MeasureTheory Set Real
set_option autoImplicit false
set_option maxHeartbeats 1650000
namespace V8.RealModel.ScreenReadPlan
noncomputable section

variable {N m : ℕ} (c : ScreenReadPlan N m)

abbrev RawBlockData := c.RawScanData × (Fin (c.pairs+c.pairs) → Reports (c.correctionSize-1))

def sequentialTallyData (α : ℝ) (z : c.RawBlockData) : c.RawScanData × PairScanTally :=
  (z.1,(c.rawScanConfig z.1.1 z.1.2).bothSides α (blockAt (fun _ => 0) z.2))

theorem rawScanConfig_eq_labelledConfig (coins : c.screenSeed.space) (pairs : Fin c.pairs → ℝ × ℝ) :
    c.rawScanConfig coins pairs = c.rawLabelledConfig coins pairs := by
  have h : rawOpeningTally c.threshold pairs = slotCount (c.rawEligible pairs) := by
    unfold rawOpeningTally slotCount
    rw [Fintype.card_subtype,Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    simp only [rawEligible,decide_eq_true_eq]
  simp only [rawScanConfig,rawLabelledConfig,h]

def labelledTallyData (α : ℝ) (z : c.RawBlockData) : c.RawScanData × PairScanTally :=
  (z.1,c.rawLabelledTally α z.1.1 z.2 z.1.2)

theorem sequentialTallyData_eq_sequential (α : ℝ) (z : c.RawBlockData) :
    c.sequentialTallyData α z =
      (z.1,((c.rawScanConfig z.1.1 z.1.2).request α).sequential
        (List.finRange (c.pairs+c.pairs)) (0,((0,0),(0,0))) z.2) := by
  let n := c.pairs+c.pairs
  let s : PairScanTally := (0,((0,0),(0,0)))
  let visits := List.finRange n
  let cfg := c.rawScanConfig z.1.1 z.1.2
  unfold sequentialTallyData
  congr 1
  rw [cfg.bothSides_eq_sequentialIndex]
  have hLen : visits.length ≤ n := by simp [visits]
  have hSeq := (cfg.request α).sequential_eq_index Prod.fst
    (cfg.request_skip_used α) (cfg.request_read_used α) (blockAt (fun _ => 0) z.2) visits hLen s
  simpa only [s,cfg,visits,n,Nat.zero_add,blockAt_below] using hSeq.symm

theorem sequentialTallyData_meas (α : ℝ) : Measurable (c.sequentialTallyData α) := by
  have he : c.sequentialTallyData α =
      (fun z => (z.1,((c.rawScanConfig z.1.1 z.1.2).request α).sequential
        (List.finRange (c.pairs+c.pairs)) (0,((0,0),(0,0))) z.2)) :=
    funext (c.sequentialTallyData_eq_sequential α)
  rw [he]
  exact measurable_fst.prodMk ((c.rawScanFamily α).sequential _ measurable_fst measurable_const measurable_snd)

theorem labelledTallyData_meas (α : ℝ) : Measurable (c.labelledTallyData α) := by
  unfold labelledTallyData rawLabelledTally
  simp only [← c.rawScanConfig_eq_labelledConfig]
  exact measurable_fst.prodMk ((c.rawScanFamily α).labelled _ measurable_fst measurable_const
    (fun i => (measurable_pi_apply i).comp measurable_snd))

def tallyLoss (μ : ℝ) (p : c.RawScanData × PairScanTally) : ℝ :=
  (c.tallyAction (rawOpeningTally c.threshold p.1.2) p.2-μ)^2

theorem tallyLoss_meas (μ : ℝ) : Measurable (c.tallyLoss μ) :=
  (((c.tallyAction_meas).comp (((rawOpeningTally_meas c.threshold).comp
    (measurable_snd.comp measurable_fst)).prodMk measurable_snd)).sub_const μ).pow_const 2

theorem clipped_loss_bound {μ x : ℝ} (hμ : μ ∈ Icc (-1:ℝ) 1) (hx : x ∈ Icc (-1:ℝ) 1) :
    (x-μ)^2 ≤ 4 := by
  have h := abs_le.mpr ⟨show -(2:ℝ) ≤ x-μ by linarith only [hx.1,hμ.2],
    show x-μ ≤ 2 by linarith only [hx.2,hμ.1]⟩
  nlinarith only [sq_abs (x-μ),mul_nonneg (sub_nonneg.mpr h) (by positivity : 0 ≤ 2+|x-μ|)]

theorem tallyLoss_mem (μ : ℝ) (hμ : μ ∈ Icc (-1:ℝ) 1) (p : c.RawScanData × PairScanTally) :
    c.tallyLoss μ p ∈ Icc 0 4 :=
  ⟨sq_nonneg _,clipped_loss_bound hμ (c.tallyAction_range _ _)⟩

theorem screenedStrategy_loss_le_labelled (α μ : ℝ) (hμ : μ ∈ Icc (-1:ℝ) 1)
    (hBig : 28 ≤ c.pairs+c.pairs) (P : Measure ℝ) [IsProbabilityMeasure P] :
    let D := c.screenSeed.law.prod (c.pairReportLaw P)
    let B := copies (copies P (c.correctionSize-1)) (c.pairs+c.pairs)
    (c.screenedStrategy α).loss μ P ≤
      (∫ z, c.tallyLoss μ (c.labelledTallyData α z) ∂D.prod B) +
      4*(c.screenSeed.law.prod (copies P N)).real (c.recordedGateQuotaFailure α) := by
  let D := c.screenSeed.law.prod (c.pairReportLaw P)
  let B := copies (copies P (c.correctionSize-1)) (c.pairs+c.pairs)
  let R := c.screenSeed.law.prod (copies P N)
  let W := copies (copies P (c.correctionSize-1)) (c.pairs+c.pairs-28)
  let Z := R.prod W
  let E : Set (c.RecordedScreen × (Fin (c.pairs+c.pairs-28) → Reports (c.correctionSize-1))) :=
    Prod.fst ⁻¹' c.recordedGateQuotaFailure α
  let f := fun z : c.RecordedScreen × (Fin (c.pairs+c.pairs-28) → Reports (c.correctionSize-1)) =>
    ((c.screenedStrategy α).output z.1-μ)^2
  let g := fun z : c.RecordedScreen × (Fin (c.pairs+c.pairs-28) → Reports (c.correctionSize-1)) =>
    c.tallyLoss μ (c.sequentialTallyData α (c.paddedScanData hBig z))
  have hP := c.paddedScanData_law hBig P
  have mOut := (c.screenedStrategy α).output_meas
  have mf : Measurable f := ((mOut.comp measurable_fst).sub_const μ).pow_const 2
  have mg : Measurable g :=
    (c.tallyLoss_meas μ).comp ((c.sequentialTallyData_meas α).comp hP.measurable)
  have hF (z : c.RecordedScreen × (Fin (c.pairs+c.pairs-28) → Reports (c.correctionSize-1))) : f z ≤ 4 := by
    apply clipped_loss_bound hμ
    rw [c.screenedStrategy_raw_output]
    exact clipLocation_mem _
  have iF : Integrable f Z := Integrable.of_mem_Icc 0 4 mf.aemeasurable
    (ae_of_all _ fun z => ⟨sq_nonneg _,hF z⟩)
  have iG : Integrable g Z := Integrable.of_mem_Icc 0 4 mg.aemeasurable
    (ae_of_all _ fun z => c.tallyLoss_mem μ hμ _)
  have hE : MeasurableSet E := (c.recordedGateQuotaFailure_meas α).preimage measurable_fst
  have h0 := ScreenGrid.loss_with_exception iF iG (fun z => (c.tallyLoss_mem μ hμ _).1) hE
    (fun z hz => by
      change z.1 ∉ c.recordedGateQuotaFailure α at hz
      have he := c.paddedSequential_eq_action α hBig z hz
      change ((c.screenedStrategy α).output z.1-μ)^2 ≤
        (c.tallyAction (rawOpeningTally c.threshold (c.pairReports z.1.2))
          (c.paddedSequentialTally α hBig z)-μ)^2
      rw [he])
    (fun z _ => hF z)
  have hFst : MeasurePreserving (Prod.fst : c.RecordedScreen ×
      (Fin (c.pairs+c.pairs-28) → Reports (c.correctionSize-1)) → c.RecordedScreen) Z R :=
    measurePreserving_fst
  have hELaw : Z.real E = R.real (c.recordedGateQuotaFailure α) := by
    simp only [E,measureReal_def]
    rw [hFst.measure_preimage (c.recordedGateQuotaFailure_meas α).nullMeasurableSet]
  have hActual := preserved_integral hFst ((mOut.sub_const μ).pow_const 2)
  have hProxy := preserved_integral hP ((c.tallyLoss_meas μ).comp (c.sequentialTallyData_meas α))
  change (∫ z, ((c.screenedStrategy α).output z-μ)^2 ∂R) = ∫ z, f z ∂Z at hActual
  change (∫ z, c.tallyLoss μ (c.sequentialTallyData α z) ∂D.prod B) = ∫ z, g z ∂Z at hProxy
  rw [← hActual,← hProxy,hELaw] at h0
  have hLaw := c.rawScan_joint_block_law α P D
  have hLLabel : (fun z : c.RawBlockData => (z.1,((c.rawScanConfig z.1.1 z.1.2).request α).labelled
      z.2 (List.finRange (c.pairs+c.pairs)) (0,((0,0),(0,0))))) = c.labelledTallyData α := by
    funext z
    unfold labelledTallyData rawLabelledTally
    rw [c.rawScanConfig_eq_labelledConfig]
  change (D.prod B).map _ = (D.prod B).map (c.sequentialTallyData α) at hLaw
  rw [hLLabel] at hLaw
  have hL := preserved_integral
    (show MeasurePreserving (c.labelledTallyData α) (D.prod B) ((D.prod B).map (c.sequentialTallyData α)) from
      ⟨c.labelledTallyData_meas α,hLaw⟩) (c.tallyLoss_meas μ)
  have hS := preserved_integral
    (show MeasurePreserving (c.sequentialTallyData α) (D.prod B) ((D.prod B).map (c.sequentialTallyData α)) from
      ⟨c.sequentialTallyData_meas α,rfl⟩) (c.tallyLoss_meas μ)
  rw [← hS, hL] at h0
  rw [(c.screenedStrategy α).loss_input]
  exact h0

end
end V8.RealModel.ScreenReadPlan
