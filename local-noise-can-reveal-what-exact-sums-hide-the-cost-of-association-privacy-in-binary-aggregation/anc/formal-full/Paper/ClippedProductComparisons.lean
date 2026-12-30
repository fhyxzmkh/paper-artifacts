import Paper.ClippedProductRatio
import Paper.ClippedProductRows256
import Paper.ClippedProductRows512
import Paper.ClippedProductRows1024
import Paper.Table2DirectRisk

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048

namespace Paper

theorem table2ClipComparison_256_4_65536 :
    let A := clippedOriginalLower 256 199 12800 126 7389 1000
    let B := clippedOriginalUpper 256 199 12800 126 7389 1000
    ∃ (hA : 0 < A) (q : MaskLaw 256),
      (∀ u, q.density u = table2IntegerData_256_4_65536.density (layerIndex u)) ∧
      Table2ClippedComparison 65536 256 (table2ClippedMask 256 199 12800 A B (by decide) hA)
        q (987/25600) := by
  dsimp only
  obtain ⟨hA, _⟩ := table2ClippedProduct_256_4_65536
  obtain ⟨q, hDensity, _, _, hCal, _, _, _⟩ := table2MaskWitness_256_4_65536
  refine ⟨hA, q, hDensity, ?_⟩
  refine table2ClippedComparison_of_rawL1 (n := 65536) (T := 256) (num := 199) (den := 12800)
    (A := clippedOriginalLower 256 199 12800 126 7389 1000) (B := clippedOriginalUpper 256 199 12800 126 7389 1000)
    (by decide) (by decide) (by decide) hA ?_ hCal
    (by norm_num [clipInputGain, clipGainSlack])
    (by norm_num [clipInputGain, clipGainSlack, directInversionErrorFactor])
    (by norm_num [clipInputGain, clipGainSlack, directInversionErrorFactor])
  rewrite [show (12800 - 199 : ℕ) = 12601 by decide,
    show (12800 + 199 : ℕ) = 12999 by decide]
  exact table2ClippedRawL1_256_4_65536

theorem table2ClipComparison_512_4_262144 :
    let A := clippedOriginalLower 512 1093 102400 253 7389 1000
    let B := clippedOriginalUpper 512 1093 102400 253 7389 1000
    ∃ (hA : 0 < A) (q : MaskLaw 512),
      (∀ u, q.density u = table2IntegerData_512_4_262144.density (layerIndex u)) ∧
      Table2ClippedComparison 262144 512 (table2ClippedMask 512 1093 102400 A B (by decide) hA)
        q (2807/102400) := by
  dsimp only
  obtain ⟨hA, _⟩ := table2ClippedProduct_512_4_262144
  obtain ⟨q, hDensity, _, _, hCal, _, _, _⟩ := table2MaskWitness_512_4_262144
  refine ⟨hA, q, hDensity, ?_⟩
  refine table2ClippedComparison_of_rawL1 (n := 262144) (T := 512) (num := 1093) (den := 102400)
    (A := clippedOriginalLower 512 1093 102400 253 7389 1000) (B := clippedOriginalUpper 512 1093 102400 253 7389 1000)
    (by decide) (by decide) (by decide) hA ?_ hCal
    (by norm_num [clipInputGain, clipGainSlack])
    (by norm_num [clipInputGain, clipGainSlack, directInversionErrorFactor])
    (by norm_num [clipInputGain, clipGainSlack, directInversionErrorFactor])
  rewrite [show (102400 - 1093 : ℕ) = 101307 by decide,
    show (102400 + 1093 : ℕ) = 103493 by decide]
  exact table2ClippedRawL1_512_4_262144

theorem table2ClipComparison_1024_4_1048576 :
    let A := clippedOriginalLower 1024 1509 204800 508 7389 1000
    let B := clippedOriginalUpper 1024 1509 204800 508 7389 1000
    ∃ (hA : 0 < A) (q : MaskLaw 1024),
      (∀ u, q.density u = table2IntegerData_1024_4_1048576.density (layerIndex u)) ∧
      Table2ClippedComparison 1048576 1024 (table2ClippedMask 1024 1509 204800 A B (by decide) hA)
        q (4791/204800) := by
  dsimp only
  obtain ⟨hA, _⟩ := table2ClippedProduct_1024_4_1048576
  obtain ⟨q, hDensity, _, _, hCal, _, _, _⟩ := table2MaskWitness_1024_4_1048576
  refine ⟨hA, q, hDensity, ?_⟩
  refine table2ClippedComparison_of_rawL1 (n := 1048576) (T := 1024) (num := 1509) (den := 204800)
    (A := clippedOriginalLower 1024 1509 204800 508 7389 1000) (B := clippedOriginalUpper 1024 1509 204800 508 7389 1000)
    (by decide) (by decide) (by decide) hA ?_ hCal
    (by norm_num [clipInputGain, clipGainSlack])
    (by norm_num [clipInputGain, clipGainSlack, directInversionErrorFactor])
    (by norm_num [clipInputGain, clipGainSlack, directInversionErrorFactor])
  rewrite [show (204800 - 1509 : ℕ) = 203291 by decide,
    show (204800 + 1509 : ℕ) = 206309 by decide]
  exact table2ClippedRawL1_1024_4_1048576

theorem table2ClipComparison_256_1_1048576 :
    let A := clippedOriginalLower 256 39 10240 128 16487 10000
    let B := clippedOriginalUpper 256 39 10240 128 16487 10000
    ∃ (hA : 0 < A) (q : MaskLaw 256),
      (∀ u, q.density u = table2IntegerData_256_1_1048576.density (layerIndex u)) ∧
      Table2ClippedComparison 1048576 256 (table2ClippedMask 256 39 10240 A B (by decide) hA)
        q (311/25600) := by
  dsimp only
  obtain ⟨hA, _⟩ := table2ClippedProduct_256_1_1048576
  obtain ⟨q, hDensity, _, _, hCal, _, _, _⟩ := table2MaskWitness_256_1_1048576
  refine ⟨hA, q, hDensity, ?_⟩
  refine table2ClippedComparison_of_rawL1 (n := 1048576) (T := 256) (num := 39) (den := 10240)
    (A := clippedOriginalLower 256 39 10240 128 16487 10000) (B := clippedOriginalUpper 256 39 10240 128 16487 10000)
    (by decide) (by decide) (by decide) hA ?_ hCal
    (by norm_num [clipInputGain, clipGainSlack])
    (by norm_num [clipInputGain, clipGainSlack, directInversionErrorFactor])
    (by norm_num [clipInputGain, clipGainSlack, directInversionErrorFactor])
  rewrite [show (10240 - 39 : ℕ) = 10201 by decide,
    show (10240 + 39 : ℕ) = 10279 by decide]
  exact table2ClippedRawL1_256_1_1048576

theorem table2ClipComparison_256_2_1048576 :
    let A := clippedOriginalLower 256 97 12800 127 13591 5000
    let B := clippedOriginalUpper 256 97 12800 127 13591 5000
    ∃ (hA : 0 < A) (q : MaskLaw 256),
      (∀ u, q.density u = table2IntegerData_256_2_1048576.density (layerIndex u)) ∧
      Table2ClippedComparison 1048576 256 (table2ClippedMask 256 97 12800 A B (by decide) hA)
        q (1253/51200) := by
  dsimp only
  obtain ⟨hA, _⟩ := table2ClippedProduct_256_2_1048576
  obtain ⟨q, hDensity, _, _, hCal, _, _, _⟩ := table2MaskWitness_256_2_1048576
  refine ⟨hA, q, hDensity, ?_⟩
  refine table2ClippedComparison_of_rawL1 (n := 1048576) (T := 256) (num := 97) (den := 12800)
    (A := clippedOriginalLower 256 97 12800 127 13591 5000) (B := clippedOriginalUpper 256 97 12800 127 13591 5000)
    (by decide) (by decide) (by decide) hA ?_ hCal
    (by norm_num [clipInputGain, clipGainSlack])
    (by norm_num [clipInputGain, clipGainSlack, directInversionErrorFactor])
    (by norm_num [clipInputGain, clipGainSlack, directInversionErrorFactor])
  rewrite [show (12800 - 97 : ℕ) = 12703 by decide,
    show (12800 + 97 : ℕ) = 12897 by decide]
  exact table2ClippedRawL1_256_2_1048576

theorem table2ClipComparison_256_4_1048576 :
    let A := clippedOriginalLower 256 383 25600 127 7389 1000
    let B := clippedOriginalUpper 256 383 25600 127 7389 1000
    ∃ (hA : 0 < A) (q : MaskLaw 256),
      (∀ u, q.density u = table2IntegerData_256_4_1048576.density (layerIndex u)) ∧
      Table2ClippedComparison 1048576 256 (table2ClippedMask 256 383 25600 A B (by decide) hA)
        q (1203/25600) := by
  dsimp only
  obtain ⟨hA, _⟩ := table2ClippedProduct_256_4_1048576
  obtain ⟨q, hDensity, _, _, hCal, _, _, _⟩ := table2MaskWitness_256_4_1048576
  refine ⟨hA, q, hDensity, ?_⟩
  refine table2ClippedComparison_of_rawL1 (n := 1048576) (T := 256) (num := 383) (den := 25600)
    (A := clippedOriginalLower 256 383 25600 127 7389 1000) (B := clippedOriginalUpper 256 383 25600 127 7389 1000)
    (by decide) (by decide) (by decide) hA ?_ hCal
    (by norm_num [clipInputGain, clipGainSlack])
    (by norm_num [clipInputGain, clipGainSlack, directInversionErrorFactor])
    (by norm_num [clipInputGain, clipGainSlack, directInversionErrorFactor])
  rewrite [show (25600 - 383 : ℕ) = 25217 by decide,
    show (25600 + 383 : ℕ) = 25983 by decide]
  exact table2ClippedRawL1_256_4_1048576

end Paper
