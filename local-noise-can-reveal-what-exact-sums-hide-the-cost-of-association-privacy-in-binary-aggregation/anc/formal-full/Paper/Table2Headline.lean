import Paper.Table2Witness1
import Paper.Table2PureLower
import Paper.Table2ApproxLower256
import Paper.DirectInversion

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Paper

theorem table2_abstract_256_bits :
    (∃ q : MaskLaw 256, PureLDP q.channel 4 ∧ Calibrated q.channel (fun _ => 987/25600) ∧
      Dfb q 65536 < ((2 : ℝ)^40)⁻¹ ∧
      (255/10^5 : ℝ) ≤ worstLoss q.channel
          (coordinateAsJoint (fun _ => ScalarRisk.invertGain 65536 (987/25600))) ∧
      worstLoss q.channel (coordinateAsJoint (fun _ => ScalarRisk.invertGain 65536 (987/25600))) <
        (265/10^5 : ℝ)) ∧
      (∀ (Q : Channel 256) (μ : Fin 256 → ℝ), Calibrated Q μ → PureLDP Q 4 →
        D Q 65536 = 0 → (17/1000 : ℝ) ≤ jointRisk 65536 Q) ∧
      (∀ (Q : Channel 256) (μ : Fin 256 → ℝ), Calibrated Q μ → ApproxLDP Q 4 (1/10^10) →
        D Q 65536 = 0 → (656/10^5 : ℝ) ≤ jointRisk 65536 Q) := by
  refine ⟨?_, fun _ _ hC hP hD => (by norm_num : (17/1000 : ℝ) ≤ 1750/10^5).trans
    (pureJointLower_256_4_65536 hC hP hD), fun _ _ hC hP hD =>
      (by norm_num : (656/10^5 : ℝ) ≤ 6562/10^6).trans (approxJointLower_256_4_65536 hC hP hD)⟩
  have H := table2_verified_of_integer_with_tolerance table2IntegerData_256_4_65536 (m := 65535)
    (h := 8) (bNum := 35007) (bDen := 250000) (rNum := 1091963) (rDen := 20000)
    (eNum := 3332161) (eDen := 16777216) (bits := 148) (ε := 4)
    (V := (2563/10^6 : ℝ)) (δ := ((2 : ℝ)^43)⁻¹)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (by norm_num [Table2IntegerData.gain, table2IntegerData_256_4_65536])
    (by decide) (table2_epsilon_lower (k := 4) (by norm_num))
    (fun j hj => by interval_cases j <;> decide) (by decide)
    (by norm_num) (by positivity) (by norm_num)
    (by norm_num [Table2IntegerData.gain, table2IntegerData_256_4_65536])
  obtain ⟨q,_,_,hP,hC,hD,_,_⟩ := H
  have hcal : Calibrated q.channel (fun _ => 987/25600) := hC
  refine ⟨q,hP,hcal,hD.trans_lt (by norm_num),?_⟩
  let _ : Nonempty (Fin table2IntegerData_256_4_65536.columns) := ⟨⟨0,by decide⟩⟩
  have hRisk := invertGain_worstLoss_uniform (n := 65536) q.channel (by decide) (by norm_num) hcal
  erw [hRisk]
  norm_num

end Paper
