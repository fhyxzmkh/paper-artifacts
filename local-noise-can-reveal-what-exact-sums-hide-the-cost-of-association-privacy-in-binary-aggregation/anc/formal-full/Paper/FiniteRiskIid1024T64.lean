import Paper.FiniteRiskIid1024T64Checks
import Paper.FiniteRiskIid1024T64Lower

set_option autoImplicit false
set_option maxRecDepth 65536

namespace Paper

open ScalarRisk

attribute [local irreducible] frontierPosteriorRisks

/-- The independent-channel entry of Table 4 at the exact independent-response gain. -/
theorem independentRiskCertificate_1024_64 :
    FrontierRiskBounds 1024 (equalGain 4 64) (ratEndpointPrior 1024) 0.11240367 0.112403705 :=
  independentRiskBounds_1024_64_of_tests iid1024T64_checked_lower iid1024T64_checked_upper

theorem table4_independent_rounded_upper_1024 :
    (frontierPosteriorRisks 1024 (equalGain 4 64) (ratEndpointPrior 1024)).2 ∈
      Set.Ioo 0.1124035 0.1124045 :=
  frontierRisk_round_upper independentRiskCertificate_1024_64 (by norm_num) (by norm_num)

theorem independentRiskGap_1024_64 :
    (frontierPosteriorRisks 1024 (equalGain 4 64) (ratEndpointPrior 1024)).2 -
      (frontierPosteriorRisks 1024 (equalGain 4 64) (ratEndpointPrior 1024)).1 < 113/10^9 := by
  have hGap : (0.112403705 : ℝ) - 0.11240367 < 113/10^9 := by norm_num
  exact frontierRisk_gap (n := 1024) (g := equalGain 4 64) (p := ratEndpointPrior 1024)
    (lo := 0.11240367) (hi := 0.112403705) (ε := 113/10^9) independentRiskCertificate_1024_64 hGap

end Paper