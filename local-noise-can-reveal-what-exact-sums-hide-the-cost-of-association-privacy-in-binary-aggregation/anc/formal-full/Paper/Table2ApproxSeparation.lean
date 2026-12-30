import Paper.Table2DirectRisk
import Paper.ApproxRiskCertificates
import Paper.ApproxRiskCertificates512
import Paper.Table2ApproxLower256

set_option autoImplicit false

namespace Paper

theorem table2ApproxSeparation_256_4_65536 :
    ∃ q : MaskLaw 256, PureLDP q.channel 4 ∧ Calibrated q.channel (fun _ => 987 / 25600) ∧
      Dfb q 65536 ≤ ((2 : ℝ)^40)⁻¹ ∧
      ∀ (Q : Channel 256) (μ : Fin 256 → ℝ),
        Calibrated Q μ → ApproxLDP Q 4 (1/10^10) → D Q 65536 = 0 →
        (5 / 2 : ℝ) * worstLoss q.channel
          (coordinateAsJoint (fun _ => ScalarRisk.invertGain 65536 (987 / 25600))) ≤ jointRisk 65536 Q := by
  obtain ⟨q,_,_,hPriv,hCal,hLeak,hLoss⟩ := table2DirectInversion_256_4_65536
  refine ⟨q,hPriv,hCal,hLeak,?_⟩
  intro Q μ hC hP hD
  refine ((mul_le_mul_of_nonneg_left hLoss (by norm_num : (0 : ℝ) ≤ 5/2)).trans
    (by norm_num : (5/2 : ℝ)*(2563/10^6) ≤ 6562/10^6)).trans ?_
  exact approxJointLower_256_4_65536 hC hP hD

theorem table2ApproxSeparation_512_4_262144 :
    ∃ q : MaskLaw 512, PureLDP q.channel 4 ∧ Calibrated q.channel (fun _ => 2807 / 102400) ∧
      Dfb q 262144 ≤ ((2 : ℝ)^40)⁻¹ ∧
      ∀ (Q : Channel 512) (μ : Fin 512 → ℝ),
        Calibrated Q μ → ApproxLDP Q 4 (1/10^10) → D Q 262144 = 0 →
        (5 / 2 : ℝ) * worstLoss q.channel
          (coordinateAsJoint (fun _ => ScalarRisk.invertGain 262144 (2807 / 102400))) ≤ jointRisk 262144 Q := by
  obtain ⟨q,_,_,hPriv,hCal,hLeak,hLoss⟩ := table2DirectInversion_512_4_262144
  refine ⟨q,hPriv,hCal,hLeak,?_⟩
  intro Q μ hC hP hD
  refine ((mul_le_mul_of_nonneg_left hLoss (by norm_num : (0 : ℝ) ≤ 5/2)).trans
    (by norm_num : (5/2 : ℝ)*(1269/10^6) ≤ 3901/10^6)).trans ?_
  exact approxJointRiskLower_512_4_262144 hC hP hD

theorem table2ApproxSeparation_1024_4_1048576 :
    ∃ q : MaskLaw 1024, PureLDP q.channel 4 ∧ Calibrated q.channel (fun _ => 4791 / 204800) ∧
      Dfb q 1048576 ≤ ((2 : ℝ)^40)⁻¹ ∧
      ∀ (Q : Channel 1024) (μ : Fin 1024 → ℝ),
        Calibrated Q μ → ApproxLDP Q 4 (1/10^10) → D Q 1048576 = 0 →
        (5 / 2 : ℝ) * worstLoss q.channel
          (coordinateAsJoint (fun _ => ScalarRisk.invertGain 1048576 (4791 / 204800))) ≤ jointRisk 1048576 Q := by
  obtain ⟨q,_,_,hPriv,hCal,hLeak,hLoss⟩ := table2DirectInversion_1024_4_1048576
  refine ⟨q,hPriv,hCal,hLeak,?_⟩
  intro Q μ hC hP hD
  refine ((mul_le_mul_of_nonneg_left hLoss (by norm_num : (0 : ℝ) ≤ 5/2)).trans
    (by norm_num : (5/2 : ℝ)*(436/10^6) ≤ 2154/10^6)).trans ?_
  exact approxJointRiskLower_1024_4_1048576 hC hP hD

theorem table2ApproxSeparation_256_1_1048576 :
    ∃ q : MaskLaw 256, PureLDP q.channel 1 ∧ Calibrated q.channel (fun _ => 311 / 25600) ∧
      Dfb q 1048576 ≤ ((2 : ℝ)^40)⁻¹ ∧
      ∀ (Q : Channel 256) (μ : Fin 256 → ℝ),
        Calibrated Q μ → ApproxLDP Q 1 (1/10^10) → D Q 1048576 = 0 →
        (5 / 2 : ℝ) * worstLoss q.channel
          (coordinateAsJoint (fun _ => ScalarRisk.invertGain 1048576 (311 / 25600))) ≤ jointRisk 1048576 Q := by
  obtain ⟨q,_,_,hPriv,hCal,hLeak,hLoss⟩ := table2DirectInversion_256_1_1048576
  refine ⟨q,hPriv,hCal,hLeak,?_⟩
  intro Q μ hC hP hD
  refine ((mul_le_mul_of_nonneg_left hLoss (by norm_num : (0 : ℝ) ≤ 5/2)).trans
    (by norm_num : (5/2 : ℝ)*(1616/10^6) ≤ 6135/10^6)).trans ?_
  exact approxJointLower_256_1_1048576 hC hP hD

theorem table2ApproxSeparation_256_2_1048576 :
    ∃ q : MaskLaw 256, PureLDP q.channel 2 ∧ Calibrated q.channel (fun _ => 1253 / 51200) ∧
      Dfb q 1048576 ≤ ((2 : ℝ)^40)⁻¹ ∧
      ∀ (Q : Channel 256) (μ : Fin 256 → ℝ),
        Calibrated Q μ → ApproxLDP Q 2 (1/10^10) → D Q 1048576 = 0 →
        (5 / 2 : ℝ) * worstLoss q.channel
          (coordinateAsJoint (fun _ => ScalarRisk.invertGain 1048576 (1253 / 51200))) ≤ jointRisk 1048576 Q := by
  obtain ⟨q,_,_,hPriv,hCal,hLeak,hLoss⟩ := table2DirectInversion_256_2_1048576
  refine ⟨q,hPriv,hCal,hLeak,?_⟩
  intro Q μ hC hP hD
  refine ((mul_le_mul_of_nonneg_left hLoss (by norm_num : (0 : ℝ) ≤ 5/2)).trans
    (by norm_num : (5/2 : ℝ)*(398/10^6) ≤ 1965/10^6)).trans ?_
  exact approxJointLower_256_2_1048576 hC hP hD

theorem table2ApproxSeparation_256_4_1048576 :
    ∃ q : MaskLaw 256, PureLDP q.channel 4 ∧ Calibrated q.channel (fun _ => 1203 / 25600) ∧
      Dfb q 1048576 ≤ ((2 : ℝ)^40)⁻¹ ∧
      ∀ (Q : Channel 256) (μ : Fin 256 → ℝ),
        Calibrated Q μ → ApproxLDP Q 4 (1/10^10) → D Q 1048576 = 0 →
        (5 / 2 : ℝ) * worstLoss q.channel
          (coordinateAsJoint (fun _ => ScalarRisk.invertGain 1048576 (1203 / 25600))) ≤ jointRisk 1048576 Q := by
  obtain ⟨q,_,_,hPriv,hCal,hLeak,hLoss⟩ := table2DirectInversion_256_4_1048576
  refine ⟨q,hPriv,hCal,hLeak,?_⟩
  intro Q μ hC hP hD
  refine ((mul_le_mul_of_nonneg_left hLoss (by norm_num : (0 : ℝ) ≤ 5/2)).trans
    (by norm_num : (5/2 : ℝ)*(108/10^6) ≤ 553/10^6)).trans ?_
  exact approxJointLower_256_4_1048576 hC hP hD

end Paper
