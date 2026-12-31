import Readout12.ProtocolCore
import Readout12.Quantizer
import V8Math.SignedBatch

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace V8.RealModel.Readout12
noncomputable section

variable {n k : ℕ}

def readoutDevice : ReadoutDevice :=
  ⟨encode, decode, encode_measurable⟩

def readoutFirstCodes (s : ReadoutCoins k) (x : SignedSite n k → ℝ) : ReadoutFirst k :=
  readoutDevice.firstCodes s x

def readoutLastCode (s : ReadoutCoins k) (x : SignedSite n k → ℝ) : Option (Fin 4096) :=
  readoutDevice.lastCode s x

def readoutContrast (s : ReadoutCoins k) (x : SignedSite n k → ℝ) (j : Fin k) : ℝ :=
  quantize 8 (signedGroupContrast x j) (s.1.1 j)

def readoutPilot (s : ReadoutCoins k) (x : SignedSite n k → ℝ) : ℝ :=
  quantize 1.05 (signedSamplePilot x) s.1.2

def readoutAnalogOutput (a : ℝ) (s : ReadoutCoins k) (x : SignedSite n k → ℝ) : ℝ :=
  let D := readoutContrast s x
  let P := readoutPilot s x
  if 213 ≤ signedWeightEnergy D then
    P + a*(quantize 1.05 (readoutAverage D x) s.2 - √2*P*readoutWeightMean D)
  else P

def readoutHardwareOutput (a : ℝ) (s : ReadoutCoins k) (x : SignedSite n k → ℝ) : ℝ :=
  readoutDevice.hardwareOutput a s x

theorem readoutHardware_usesCodes (a : ℝ) (s : ReadoutCoins k) (x : SignedSite n k → ℝ) :
    readoutHardwareOutput a s x =
      clipLocation (readoutDevice.decodeTrace a (readoutFirstCodes s x) (readoutLastCode s x)) :=
  rfl

theorem readoutHardware_eq (a : ℝ) (s : ReadoutCoins k) (x : SignedSite n k → ℝ) :
    readoutHardwareOutput a s x = clipLocation (readoutAnalogOutput a s x) :=
  readoutDevice.hardwareOutput_eq a s x

theorem readoutLastCode_of_stop (s : ReadoutCoins k) (x : SignedSite n k → ℝ)
    (h : signedWeightEnergy (readoutContrast s x) < 213) :
    readoutLastCode s x = none :=
  readoutDevice.lastCode_of_stop s x h

theorem readoutLastCode_of_active (s : ReadoutCoins k) (x : SignedSite n k → ℝ)
    (h : 213 ≤ signedWeightEnergy (readoutContrast s x)) :
    readoutLastCode s x =
      some (encode 1.05 (readoutAverage (readoutContrast s x) x) s.2) := by
  let D := readoutContrast s x
  change (if 213 ≤ signedWeightEnergy D then
      some (encode 1.05 (rowRead (readoutRows n D none) x) s.2) else none) = _
  rw [ite_eq_left h]
  have hrow : readoutRows n D none = readoutLastRow n D := by
    change (if 213 ≤ signedWeightEnergy D then readoutLastRow n D else 0) = _
    rw [ite_eq_left h]
  rw [hrow, readout_last_eq _ (lt_of_lt_of_le (by norm_num) h)]

theorem readoutFirst_card (k : ℕ) : Fintype.card (Option (Fin k)) = k+1 := by simp

theorem readout_codeCard : Fintype.card (Fin 4096) = 2^12 := by norm_num

theorem readout_queryCount_le (s : ReadoutCoins k) (x : SignedSite n k → ℝ) :
    readoutDevice.queryCount s x ≤ k+2 :=
  readoutDevice.queryCount_le s x

/-- The exact-read model can execute the finite protocol by applying the
    encoder locally after each raw scalar read. -/
def readoutPlan (n k : ℕ) (a : ℝ) :
    LinearPlan (SignedSite n k) (SignedSlot k) (readoutSeed k).space :=
  readoutDevice.exactPlan n k a

theorem readoutPlan_output (hn : 0 < n) (a : ℝ) (s : ReadoutCoins k)
    (x : SignedSite n k → ℝ) :
    planOutput (readoutPlan n k a) (s,x) = clipLocation (readoutAnalogOutput a s x) :=
  (readoutDevice.exactPlan_output hn a s x).trans (readoutHardware_eq a s x)

theorem readoutPlan_halfCap (hn : 2 ≤ n) (a : ℝ) (s : ReadoutCoins k)
    (x : SignedSite n k → ℝ) :
    HalfCap (realizedRows (readoutPlan n k a) (s,x)) :=
  readoutDevice.exactPlan_halfCap hn a s x

theorem readoutPlan_allowed (hn : 2 ≤ n) (a : ℝ) :
    AllowedPlan HalfCap true (readoutPlan n k a) :=
  readoutDevice.exactPlan_allowed hn a

theorem readoutOutput_meas (hn : 0 < n) (a : ℝ) :
    Measurable (fun z : ReadoutCoins k × (SignedSite n k → ℝ) =>
      clipLocation (readoutAnalogOutput a z.1 z.2)) := by
  have he : (fun z : ReadoutCoins k × (SignedSite n k → ℝ) =>
      clipLocation (readoutAnalogOutput a z.1 z.2)) = planOutput (readoutPlan n k a) := by
    funext z
    exact (readoutPlan_output hn a z.1 z.2).symm
  rw [he]
  exact planOutput_meas _

def readoutSites (n k : ℕ) : Fin (n+4*k) ≃ SignedSite n k :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, signed_card_site])

def readoutSlots (k : ℕ) : Fin (k+2) ≃ SignedSlot k :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, signed_card_slot])

def readoutFinPlan (n k : ℕ) (a : ℝ) :
    LinearPlan (Fin (n+4*k)) (Fin (k+2)) (readoutSeed k).space :=
  renamePlan (readoutSites n k) (readoutSlots k) (readoutPlan n k a)

theorem readoutFinPlan_allowed (hn : 2 ≤ n) (a : ℝ) :
    AllowedPlan HalfCap true (readoutFinPlan n k a) :=
  rename_allowed (readoutSites n k) (readoutSlots k)
    (fun _ => rename_half (readoutSites n k) (readoutSlots k)) (readoutPlan_allowed hn a)

def readoutStrategy (n k : ℕ) (a : ℝ) : QueryStrategy (n+4*k) (k+2) :=
  packedStrategy (readoutSeed k) (readoutFinPlan n k a)

theorem readoutStrategy_fits (n k : ℕ) (a : ℝ) : (readoutStrategy n k a).Fits 2 :=
  packedStrategy_fits _ _

theorem readoutStrategy_halfCap (hn : 2 ≤ n) (a : ℝ)
    (w : ReadoutCoins k × (Fin (n+4*k) → ℝ)) :
    HalfCap ((readoutStrategy n k a).policy.realized w) :=
  packedStrategy_halfCap _ (readoutFinPlan_allowed hn a) w

theorem readoutStrategy_output (hn : 0 < n) (a : ℝ) (s : ReadoutCoins k)
    (x : Fin (n+4*k) → ℝ) :
    (readoutStrategy n k a).output (s,x) =
      clipLocation (readoutAnalogOutput a s (relabel (readoutSites n k) x)) := by
  calc
    _ = planOutput (readoutFinPlan n k a) (s,x) :=
      congrFun (packedStrategy_output (readoutSeed k) (readoutFinPlan n k a)) (s,x)
    _ = planOutput (readoutPlan n k a) (s,relabel (readoutSites n k) x) :=
      rename_output (readoutSites n k) (readoutSlots k) (readoutPlan n k a) s x
    _ = _ := readoutPlan_output hn a s _

theorem readoutStrategy_risk (n k : ℕ) (a ε : ℝ) :
    (readoutStrategy n k a).risk ε = sSup (planLosses (readoutSeed k) (readoutPlan n k a) ε) := by
  rw [readoutStrategy, packedStrategy_risk, readoutFinPlan, rename_losses]

theorem readoutStrategy_loss (hn : 0 < n) (a μ : ℝ) (P : Measure ℝ) [IsProbabilityMeasure P] :
    (readoutStrategy n k a).loss μ P =
      ∫ z, (clipLocation (readoutAnalogOutput a z.1 z.2) - μ)^2 ∂
        planLaw (SignedSite n k) (readoutSeed k) P := by
  rw [QueryStrategy.loss_input, readoutStrategy, packedStrategy_output, readoutFinPlan]
  change (∫ z : (readoutSeed k).space × (Fin (n+4*k) → ℝ),
    (planOutput (renamePlan (readoutSites n k) (readoutSlots k) (readoutPlan n k a)) z - μ)^2 ∂
      planLaw (Fin (n+4*k)) (readoutSeed k) P) = _
  rw [rename_loss]
  apply integral_congr_ae
  refine ae_of_all _ ?_
  rintro ⟨s,x⟩
  change ReadoutCoins k at s
  exact congrArg (fun w : ℝ => (w-μ)^2) (readoutPlan_output hn a s x)

theorem readoutCappedMinimax_le (hn : 2 ≤ n) (a ε : ℝ) :
    cappedBatchMinimax (n+4*k) (k+2) 2 ε ≤ sSup (planLosses (readoutSeed k) (readoutPlan n k a) ε) := by
  rw [capped_batch_two, ← rename_losses (readoutSites n k) (readoutSlots k)]
  exact linearMinimax_le_plan (readoutFinPlan_allowed hn a) ε

end
end V8.RealModel.Readout12
