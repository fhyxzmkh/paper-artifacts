import Readout12.ConditionalRisk
import Readout12.RiskAssembly
import Readout12.GoodEvent
import V8Math.SignedSummaryExample

open MeasureTheory ProbabilityTheory Real Set
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace V8.RealModel.Readout12
noncomputable section

def verifiedRiskBound : ℝ :=
  idealBound + 2 * √idealBound * biasBound + addedVariance + biasBound^2 + 4 * badBound

/-- The bound uses the i.i.d. report law of the paper, with three independent sources
    of readout coins and the exact simulation of the finite-transcript protocol. -/
theorem readout_raw_risk {μ : ℝ} (hμ : μ ∈ Icc (-1 : ℝ) 1)
    {P : Measure ℝ} (hP : InBand μ epsilon P) :
    (∫ z, (planOutput (readoutPlan pilotCount groupCount gain) z - μ)^2 ∂
      planLaw (SignedSite pilotCount groupCount) (readoutSeed groupCount) P) ≤ verifiedRiskBound := by
  let _ := hP.1
  have hn : 0 < pilotCount := by norm_num [pilotCount, groupCount, sampleSize]
  let ν := ∫ y, y ∂P
  let G := {x : Sample | readoutGood ν μ x}
  let L := fun z : ReadoutCoins groupCount × Sample =>
    (clipLocation (readoutAnalogOutput gain z.1 z.2) - μ)^2
  have mL : Measurable L := ((readoutOutput_meas hn gain).sub_const μ).pow_const _
  have hL (z : ReadoutCoins groupCount × Sample) : L z ∈ Icc (0 : ℝ) 4 := by
    change (clipLocation (readoutAnalogOutput gain z.1 z.2) - μ)^2 ∈ Icc (0 : ℝ) 4
    refine ⟨sq_nonneg _, ?_⟩
    exact (congrArg (fun a : ℝ => (a - μ)^2)
      (readoutPlan_output hn gain z.1 z.2).symm).trans_le (planLoss_bound _ hμ z)
  obtain ⟨hi, hR⟩ := ideal_risk hP
  have hBad : (sampleLaw P).real Gᶜ ≤ badBound := (readout_good_failure hP).le
  have hν : |ν - μ| ≤ 0.012 := (readout_mean_shift hP).le
  calc
    _ = ∫ z, L z ∂(readoutCoinLaw groupCount).prod (sampleLaw P) := by
      have he : (fun z : ReadoutCoins groupCount × Sample =>
          (planOutput (readoutPlan pilotCount groupCount gain) z - μ)^2) = L := by
        funext z
        exact congrArg (fun a : ℝ => (a - μ)^2) (readoutPlan_output hn gain z.1 z.2)
      change (∫ z : ReadoutCoins groupCount × Sample,
          (planOutput (readoutPlan pilotCount groupCount gain) z - μ)^2 ∂
          (readoutCoinLaw groupCount).prod (sampleLaw P)) = _
      rw [he]
    _ ≤ verifiedRiskBound := integrate_good_mse mL (ideal_meas.sub_const μ)
      (readoutGood_meas ν μ) hL hi hR hBad (fun x hx => good_conditional_mse hμ hν hx)

def finiteStrategy : QueryStrategy 1000000 2900 := readoutStrategy pilotCount groupCount gain

theorem finiteStrategy_two_batches : finiteStrategy.Fits 2 := readoutStrategy_fits _ _ _

theorem finiteStrategy_halfCap (z : finiteStrategy.seed.space × (Fin 1000000 → ℝ)) :
    HalfCap (finiteStrategy.policy.realized z) :=
  readoutStrategy_halfCap (by norm_num [pilotCount, sampleSize, groupCount]) gain z

theorem finiteStrategy_codes (s : ReadoutCoins groupCount) (x : Sample) :
    Fintype.card Code = 2^12 ∧ readoutDevice.queryCount s x ≤ 2900 ∧
      readoutHardwareOutput gain s x =
        clipLocation (readoutDevice.decodeTrace gain (readoutFirstCodes s x) (readoutLastCode s x)) :=
  ⟨readout_codeCard, readout_queryCount_le s x, readoutHardware_usesCodes gain s x⟩

/-- On every report vector and seed, the strategy output uses just the finite transcript. -/
theorem finiteStrategy_output_codes (s : ReadoutCoins groupCount) (x : Fin 1000000 → ℝ) :
    let y := relabel (readoutSites pilotCount groupCount) x
    finiteStrategy.output (s,x) =
      clipLocation (readoutDevice.decodeTrace gain (readoutFirstCodes s y) (readoutLastCode s y)) := by
  have hn : 0 < pilotCount := by norm_num [pilotCount, sampleSize, groupCount]
  dsimp only
  change (readoutStrategy pilotCount groupCount gain).output (s,x) = _
  exact (readoutStrategy_output hn gain s x).trans
    ((readoutHardware_eq gain s _).symm.trans (readoutHardware_usesCodes gain s _))
theorem finiteStrategy_risk : finiteStrategy.risk epsilon < 0.000128893 := by
  change (readoutStrategy pilotCount groupCount gain).risk epsilon < readoutBound
  rw [readoutStrategy_risk]
  have hnonempty : (planLosses (readoutSeed groupCount)
      (readoutPlan pilotCount groupCount gain) epsilon).Nonempty :=
    planLosses_nonempty _ _ (by norm_num [epsilon])
  refine (csSup_le hnonempty ?_).trans_lt (show verifiedRiskBound < readoutBound from readout_numeric)
  rintro _ ⟨μ, hμ, P, hP, rfl⟩
  exact readout_raw_risk hμ hP

theorem finite_readout_fixed_lower :
    0.00012921 < cappedBatchMinimax 1000000 5800 1 epsilon :=
  signed_example_lower_bounds.1

/-- A 12-bit, at most two-batch protocol attains the stated uniform risk.
    Its exact-real simulation meets the same leverage cap for every path. -/
theorem finite_readout12 :
    Fintype.card Code = 2^12 ∧ finiteStrategy.Fits 2 ∧
      (∀ s : ReadoutCoins groupCount, ∀ x : Sample, readoutDevice.queryCount s x ≤ 2900) ∧
      (∀ (s : ReadoutCoins groupCount) (x : Fin 1000000 → ℝ),
        let y := relabel (readoutSites pilotCount groupCount) x
        finiteStrategy.output (s,x) =
          clipLocation (readoutDevice.decodeTrace gain (readoutFirstCodes s y) (readoutLastCode s y))) ∧
      (∀ z : finiteStrategy.seed.space × (Fin 1000000 → ℝ),
        HalfCap (finiteStrategy.policy.realized z)) ∧
      finiteStrategy.risk 0.015 < 0.000128893 ∧
      0.00012921 < cappedBatchMinimax 1000000 5800 1 0.015 :=
  ⟨readout_codeCard, finiteStrategy_two_batches, fun s x => (finiteStrategy_codes s x).2.1,
    finiteStrategy_output_codes, finiteStrategy_halfCap, finiteStrategy_risk, finite_readout_fixed_lower⟩

/-- The original exact-real fixed optimum is finite and takes strictly more
    than twice the stated 12-bit protocol's query budget at the stated target. -/
theorem finite_readout_target_separation :
    ∃ mFixed : ℕ,
      signedTargetBudget 1000000 1 epsilon (target / capSquare epsilon) = (mFixed : WithTop ℕ) ∧
      2 * 2900 < mFixed ∧ finiteStrategy.risk epsilon < target := by
  obtain ⟨m, _, hm, _, hgt, _⟩ := signed_summary_target
  exact ⟨m, hm, hgt, finiteStrategy_risk.trans (by norm_num [target])⟩

end
end V8.RealModel.Readout12
