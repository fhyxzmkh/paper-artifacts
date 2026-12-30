import Paper.FiniteRiskFrontierBounds
import Paper.FiniteFrontierRows64

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

namespace Paper

open ScalarRisk

/-- The rational gain obtained directly from the original normalized gain at T=64. -/
def table4_order2_gain : ℚ := 376254872438721 / 2000000000000000

theorem table4_order2_channel :
    FiniteFrontierCertificate 64 2 (table4_order2_gain : ℝ) := by
  simpa only [table4_order2_gain, Rat.cast_div, Rat.cast_ofNat] using frontierCertificate_64_2

private def gainRef : ℚ := 276017 / 1467181

def table4_order2_prior (r : Fin 33) : ℚ :=
  if r.val = 16 then 17230899 / 10^9
  else if r.val = 0 ∨ r = Fin.last 32 then 982769101 / (2 * 10^9) else 0

private theorem hPrior (r : Fin 33) : 0 ≤ table4_order2_prior r := by
  unfold table4_order2_prior
  split
  · norm_num
  · split <;> norm_num

private theorem hSum : ∑ r, table4_order2_prior r = 1 := by
  decide +kernel

theorem table4_order2_risk_32 :
    FrontierRiskBounds 32 (table4_order2_gain : ℝ) table4_order2_prior 0.10075390 0.10075394 := by
  refine scalarPosteriorCertificate_of_rat table4_order2_prior hPrior hSum
    (g₀ := gainRef) (a := 100753909 / 10^9) (b := 100753925 / 10^9)
    (δ := 2 / 10^12) (e := 1 / 10^9) ?_ ?_ (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
  · norm_num [table4_order2_gain, Set.mem_Icc]
  · norm_num [gainRef, Set.mem_Icc]
  · norm_num [gainRef, table4_order2_gain, abs_sub_le_iff]
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num

theorem table4_order2_rounded_upper_32 :
    (frontierPosteriorRisks 32 (table4_order2_gain : ℝ) table4_order2_prior).2 ∈
      Set.Ioo 0.1007535 0.1007545 :=
  frontierRisk_round_upper table4_order2_risk_32 (by norm_num) (by norm_num)

end Paper
