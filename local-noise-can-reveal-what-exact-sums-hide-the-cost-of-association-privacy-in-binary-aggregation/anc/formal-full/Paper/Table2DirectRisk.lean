import Paper.DirectInversion
import Paper.Table2Witness1
import Paper.Table2Witness2
import Paper.Table2Witness3
import Paper.Table2Witness4
import Paper.Table2Witness5
import Paper.Table2Witness6

set_option autoImplicit false

namespace Paper

theorem table2DirectInversion_256_4_65536 :
    ∃ q : MaskLaw 256,
      (∀ u, q.density u = table2IntegerData_256_4_65536.density (layerIndex u)) ∧
      (∀ I : Finset (Fin 256), I.card ≤ 8 → q.moment I = (987 / 25600 : ℝ)^I.card) ∧
      PureLDP q.channel 4 ∧
      Calibrated q.channel (fun _ => 987 / 25600) ∧
      Dfb q 65536 ≤ ((2 : ℝ)^40)⁻¹ ∧
      worstLoss q.channel (coordinateAsJoint (fun _ => ScalarRisk.invertGain 65536 (987 / 25600))) ≤
        (2563 / 10^6 : ℝ) := by
  obtain ⟨q,hD,hMom,hPriv,hcal,hLeak,_,_⟩ := table2MaskWitness_256_4_65536
  refine ⟨q,hD,hMom,hPriv,hcal,hLeak,?_⟩
  rw [invertGain_worstLoss_uniform q.channel (by decide) (by norm_num) hcal]
  norm_num

theorem table2DirectInversion_512_4_262144 :
    ∃ q : MaskLaw 512,
      (∀ u, q.density u = table2IntegerData_512_4_262144.density (layerIndex u)) ∧
      (∀ I : Finset (Fin 512), I.card ≤ 8 → q.moment I = (2807 / 102400 : ℝ)^I.card) ∧
      PureLDP q.channel 4 ∧
      Calibrated q.channel (fun _ => 2807 / 102400) ∧
      Dfb q 262144 ≤ ((2 : ℝ)^40)⁻¹ ∧
      worstLoss q.channel (coordinateAsJoint (fun _ => ScalarRisk.invertGain 262144 (2807 / 102400))) ≤
        (1269 / 10^6 : ℝ) := by
  obtain ⟨q,hD,hMom,hPriv,hcal,hLeak,_,_⟩ := table2MaskWitness_512_4_262144
  refine ⟨q,hD,hMom,hPriv,hcal,hLeak,?_⟩
  rw [invertGain_worstLoss_uniform q.channel (by decide) (by norm_num) hcal]
  norm_num

theorem table2DirectInversion_1024_4_1048576 :
    ∃ q : MaskLaw 1024,
      (∀ u, q.density u = table2IntegerData_1024_4_1048576.density (layerIndex u)) ∧
      (∀ I : Finset (Fin 1024), I.card ≤ 6 → q.moment I = (4791 / 204800 : ℝ)^I.card) ∧
      PureLDP q.channel 4 ∧
      Calibrated q.channel (fun _ => 4791 / 204800) ∧
      Dfb q 1048576 ≤ ((2 : ℝ)^40)⁻¹ ∧
      worstLoss q.channel (coordinateAsJoint (fun _ => ScalarRisk.invertGain 1048576 (4791 / 204800))) ≤
        (436 / 10^6 : ℝ) := by
  obtain ⟨q,hD,hMom,hPriv,hcal,hLeak,_,_⟩ := table2MaskWitness_1024_4_1048576
  refine ⟨q,hD,hMom,hPriv,hcal,hLeak,?_⟩
  rw [invertGain_worstLoss_uniform q.channel (by decide) (by norm_num) hcal]
  norm_num

theorem table2DirectInversion_256_1_1048576 :
    ∃ q : MaskLaw 256,
      (∀ u, q.density u = table2IntegerData_256_1_1048576.density (layerIndex u)) ∧
      (∀ I : Finset (Fin 256), I.card ≤ 6 → q.moment I = (311 / 25600 : ℝ)^I.card) ∧
      PureLDP q.channel 1 ∧
      Calibrated q.channel (fun _ => 311 / 25600) ∧
      Dfb q 1048576 ≤ ((2 : ℝ)^40)⁻¹ ∧
      worstLoss q.channel (coordinateAsJoint (fun _ => ScalarRisk.invertGain 1048576 (311 / 25600))) ≤
        (1616 / 10^6 : ℝ) := by
  obtain ⟨q,hD,hMom,hPriv,hcal,hLeak,_,_⟩ := table2MaskWitness_256_1_1048576
  refine ⟨q,hD,hMom,hPriv,hcal,hLeak,?_⟩
  rw [invertGain_worstLoss_uniform q.channel (by decide) (by norm_num) hcal]
  norm_num

theorem table2DirectInversion_256_2_1048576 :
    ∃ q : MaskLaw 256,
      (∀ u, q.density u = table2IntegerData_256_2_1048576.density (layerIndex u)) ∧
      (∀ I : Finset (Fin 256), I.card ≤ 6 → q.moment I = (1253 / 51200 : ℝ)^I.card) ∧
      PureLDP q.channel 2 ∧
      Calibrated q.channel (fun _ => 1253 / 51200) ∧
      Dfb q 1048576 ≤ ((2 : ℝ)^40)⁻¹ ∧
      worstLoss q.channel (coordinateAsJoint (fun _ => ScalarRisk.invertGain 1048576 (1253 / 51200))) ≤
        (398 / 10^6 : ℝ) := by
  obtain ⟨q,hD,hMom,hPriv,hcal,hLeak,_,_⟩ := table2MaskWitness_256_2_1048576
  refine ⟨q,hD,hMom,hPriv,hcal,hLeak,?_⟩
  rw [invertGain_worstLoss_uniform q.channel (by decide) (by norm_num) hcal]
  norm_num

theorem table2DirectInversion_256_4_1048576 :
    ∃ q : MaskLaw 256,
      (∀ u, q.density u = table2IntegerData_256_4_1048576.density (layerIndex u)) ∧
      (∀ I : Finset (Fin 256), I.card ≤ 6 → q.moment I = (1203 / 25600 : ℝ)^I.card) ∧
      PureLDP q.channel 4 ∧
      Calibrated q.channel (fun _ => 1203 / 25600) ∧
      Dfb q 1048576 ≤ ((2 : ℝ)^40)⁻¹ ∧
      worstLoss q.channel (coordinateAsJoint (fun _ => ScalarRisk.invertGain 1048576 (1203 / 25600))) ≤
        (108 / 10^6 : ℝ) := by
  obtain ⟨q,hD,hMom,hPriv,hcal,hLeak,_,_⟩ := table2MaskWitness_256_4_1048576
  refine ⟨q,hD,hMom,hPriv,hcal,hLeak,?_⟩
  rw [invertGain_worstLoss_uniform q.channel (by decide) (by norm_num) hcal]
  norm_num

end Paper
