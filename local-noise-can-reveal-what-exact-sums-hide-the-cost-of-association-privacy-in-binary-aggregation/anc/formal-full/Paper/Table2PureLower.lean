import Paper.PureRiskCertificates
import Paper.Prop8

set_option autoImplicit false

namespace Paper

private theorem pure_D_zero_lower_of_scalar {n T : ℕ} {ε L : ℝ}
    (hn : 2 ≤ n) (hT : 0 < T) (hε : 0 < ε) (hL : L ≤ ScalarRisk.Rn n (equalGain ε T))
    {Q : Channel T} {μ : Fin T → ℝ} (hc : Calibrated Q μ) (hp : PureLDP Q ε)
    (hd : D Q n = 0) : L ≤ jointRisk n Q := by
  have h := (proposition8_optimal_equalGain hε hT hn hc hp hd).1
  rw [(equalGainMask_risk hε hT).1] at h
  exact hL.trans h

theorem pureJointLower_256_4_65536 {Q : Channel 256} {μ : Fin 256 → ℝ}
    (hc : Calibrated Q μ) (hp : PureLDP Q 4) (hd : D Q 65536 = 0) :
    (1750 / 10^5 : ℝ) ≤ jointRisk 65536 Q :=
  pure_D_zero_lower_of_scalar (by decide) (by decide) (by norm_num)
    pureRiskLower_256_4_65536 hc hp hd

theorem pureJointLower_512_4_262144 {Q : Channel 512} {μ : Fin 512 → ℝ}
    (hc : Calibrated Q μ) (hp : PureLDP Q 4) (hd : D Q 262144 = 0) :
    (1776 / 10^5 : ℝ) ≤ jointRisk 262144 Q :=
  pure_D_zero_lower_of_scalar (by decide) (by decide) (by norm_num)
    pureRiskLower_512_4_262144 hc hp hd

theorem pureJointLower_1024_4_1048576 {Q : Channel 1024} {μ : Fin 1024 → ℝ}
    (hc : Calibrated Q μ) (hp : PureLDP Q 4) (hd : D Q 1048576 = 0) :
    (1789 / 10^5 : ℝ) ≤ jointRisk 1048576 Q :=
  pure_D_zero_lower_of_scalar (by decide) (by decide) (by norm_num)
    pureRiskLower_1024_4_1048576 hc hp hd

theorem pureJointLower_256_1_1048576 {Q : Channel 256} {μ : Fin 256 → ℝ}
    (hc : Calibrated Q μ) (hp : PureLDP Q 1) (hd : D Q 1048576 = 0) :
    (1789 / 10^5 : ℝ) ≤ jointRisk 1048576 Q :=
  pure_D_zero_lower_of_scalar (by decide) (by decide) (by norm_num)
    pureRiskLower_256_1_1048576 hc hp hd

theorem pureJointLower_256_2_1048576 {Q : Channel 256} {μ : Fin 256 → ℝ}
    (hc : Calibrated Q μ) (hp : PureLDP Q 2) (hd : D Q 1048576 = 0) :
    (956 / 10^5 : ℝ) ≤ jointRisk 1048576 Q :=
  pure_D_zero_lower_of_scalar (by decide) (by decide) (by norm_num)
    pureRiskLower_256_2_1048576 hc hp hd

theorem pureJointLower_256_4_1048576 {Q : Channel 256} {μ : Fin 256 → ℝ}
    (hc : Calibrated Q μ) (hp : PureLDP Q 4) (hd : D Q 1048576 = 0) :
    (332 / 10^5 : ℝ) ≤ jointRisk 1048576 Q :=
  pure_D_zero_lower_of_scalar (by decide) (by decide) (by norm_num)
    pureRiskLower_256_4_1048576 hc hp hd

end Paper
