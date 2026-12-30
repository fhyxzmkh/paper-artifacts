import Paper.ApproxRiskCertificates256

set_option autoImplicit false

namespace Paper

private theorem approx_D_zero_lower_of_scalar {n T : ℕ} {ε L : ℝ}
    (hn : 2 ≤ n) (hT : 0 < T) (hε : 0 < ε) (hL : L ≤ ScalarRisk.Rn n (approxOptimalGain T ε (1/10^10)))
    {Q : Channel T} {μ : Fin T → ℝ} (hc : Calibrated Q μ) (hp : ApproxLDP Q ε (1/10^10))
    (hd : D Q n = 0) : L ≤ jointRisk n Q :=
  hL.trans (corollary10_exact_minimax hT hn hε (by norm_num) (by norm_num) hc hp hd)

theorem approxJointLower_256_4_65536 {Q : Channel 256} {μ : Fin 256 → ℝ}
    (hc : Calibrated Q μ) (hp : ApproxLDP Q 4 (1/10^10)) (hd : D Q 65536 = 0) :
    (6562 / 10^6 : ℝ) ≤ jointRisk 65536 Q :=
  approx_D_zero_lower_of_scalar (by decide) (by decide) (by norm_num)
    approxRiskLower_256_4_65536 hc hp hd

theorem approxJointLower_256_1_1048576 {Q : Channel 256} {μ : Fin 256 → ℝ}
    (hc : Calibrated Q μ) (hp : ApproxLDP Q 1 (1/10^10)) (hd : D Q 1048576 = 0) :
    (6135 / 10^6 : ℝ) ≤ jointRisk 1048576 Q :=
  approx_D_zero_lower_of_scalar (by decide) (by decide) (by norm_num)
    approxRiskLower_256_1_1048576 hc hp hd

theorem approxJointLower_256_2_1048576 {Q : Channel 256} {μ : Fin 256 → ℝ}
    (hc : Calibrated Q μ) (hp : ApproxLDP Q 2 (1/10^10)) (hd : D Q 1048576 = 0) :
    (1965 / 10^6 : ℝ) ≤ jointRisk 1048576 Q :=
  approx_D_zero_lower_of_scalar (by decide) (by decide) (by norm_num)
    approxRiskLower_256_2_1048576 hc hp hd

theorem approxJointLower_256_4_1048576 {Q : Channel 256} {μ : Fin 256 → ℝ}
    (hc : Calibrated Q μ) (hp : ApproxLDP Q 4 (1/10^10)) (hd : D Q 1048576 = 0) :
    (553 / 10^6 : ℝ) ≤ jointRisk 1048576 Q :=
  approx_D_zero_lower_of_scalar (by decide) (by decide) (by norm_num)
    approxRiskLower_256_4_1048576 hc hp hd

end Paper
