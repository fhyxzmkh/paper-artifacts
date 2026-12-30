import Paper.FiniteRiskFrontierBounds
import Paper.FiniteFrontierRows64

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

namespace Paper

open ScalarRisk

/-- The rational gain obtained directly from the original normalized gain at T=64. -/
def table4_order3_gain : ℚ := 125585240021157 / 1000000000000000

theorem table4_order3_channel :
    FiniteFrontierCertificate 64 3 (table4_order3_gain : ℝ) := by
  simpa only [table4_order3_gain, Rat.cast_div, Rat.cast_ofNat] using frontierCertificate_64_3

private def gainRef : ℚ := 250531 / 1994908

def table4_order3_prior : Fin 33 → ℚ := ratEndpointPrior 32

private theorem hPrior (r : Fin 33) : 0 ≤ table4_order3_prior r :=
  ratEndpointPrior_nonneg 32 r

private theorem hSum : ∑ r, table4_order3_prior r = 1 :=
  ratEndpointPrior_sum (by decide)

theorem table4_order3_risk_32 :
    FrontierRiskBounds 32 (table4_order3_gain : ℝ) table4_order3_prior 0.16118664 0.16118667 := by
  refine scalarPosteriorCertificate_of_rat table4_order3_prior hPrior hSum
    (g₀ := gainRef) (a := 161186646 / 10^9) (b := 161186660 / 10^9)
    (δ := 2 / 10^12) (e := 1 / 10^9) ?_ ?_ (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
  · norm_num [table4_order3_gain, Set.mem_Icc]
  · norm_num [gainRef, Set.mem_Icc]
  · norm_num [gainRef, table4_order3_gain, abs_sub_le_iff]
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num

theorem table4_order3_rounded_upper_32 :
    (frontierPosteriorRisks 32 (table4_order3_gain : ℝ) table4_order3_prior).2 ∈
      Set.Ioo 0.1611865 0.1611875 :=
  frontierRisk_round_upper table4_order3_risk_32 (by norm_num) (by norm_num)

end Paper
