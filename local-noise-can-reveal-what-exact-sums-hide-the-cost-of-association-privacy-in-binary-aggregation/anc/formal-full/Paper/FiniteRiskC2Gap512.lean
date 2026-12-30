import Paper.FiniteRiskC2CriticalGap
import Paper.FiniteRiskC2_512_16_cap
import Paper.FiniteRiskC2_512_16_pair
import Paper.FiniteRiskC2_512_16_iid
import Paper.FiniteRiskC2_512_16_triple
import Paper.FiniteRiskC2_512_16_four
import Paper.FiniteRiskC2_512_64_cap
import Paper.FiniteRiskC2_512_64_pair
import Paper.FiniteRiskC2_512_64_triple
import Paper.FiniteRiskC2_512_64_four
import Paper.FiniteRiskC2_512_256_cap
import Paper.FiniteRiskC2_512_256_triple
import Paper.FiniteRiskC2_512_256_four
import Paper.FiniteRiskIid512T64
import Paper.FiniteRiskIidLowGain

set_option autoImplicit false
set_option maxRecDepth 16384

namespace Paper

open ScalarRisk

private theorem c2Bounds_512_64_iid :
    FrontierRiskBounds 512 (equalGain 4 64) (ratEndpointPrior 512) 0.16247047 0.162470498 :=
  independentRiskCertificate_512_64

/-- The fifteen Appendix C.2 gaps at population size 512, grouped by dimension. -/
noncomputable def finiteC2RiskGaps_512 : List ℝ :=
  [
    frontierRiskGapOfBounds (c2Risk_512_16_cap 0),
    frontierRiskGapOfBounds c2Risk_512_16_pair,
    frontierRiskGapOfBounds c2Risk_512_16_iid,
    frontierRiskGapOfBounds c2Risk_512_16_triple,
    frontierRiskGapOfBounds c2Risk_512_16_four,
    frontierRiskGapOfBounds (c2Risk_512_64_cap 0),
    frontierRiskGapOfBounds c2Risk_512_64_pair,
    frontierRiskGapOfBounds c2Bounds_512_64_iid,
    frontierRiskGapOfBounds c2Risk_512_64_triple,
    frontierRiskGapOfBounds c2Risk_512_64_four,
    frontierRiskGapOfBounds (c2Risk_512_256_cap 0),
    frontierRiskGapOfBounds c2Risk_512_256_pair,
    (frontierPosteriorRisks 512 (equalGain 4 256) (ratEndpointPrior 512)).2 -
      (frontierPosteriorRisks 512 (equalGain 4 256) (ratEndpointPrior 512)).1,
    frontierRiskGapOfBounds c2Risk_512_256_triple,
    frontierRiskGapOfBounds c2Risk_512_256_four
  ]

attribute [local irreducible] frontierRiskGapOfBounds frontierPosteriorRisks

theorem finiteC2RiskGaps_512_lt {gap : ℝ} (h : gap ∈ finiteC2RiskGaps_512) :
    gap < 113/10^9 := by
  simp only [finiteC2RiskGaps_512, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact frontierRiskGapOfBounds_lt (c2Risk_512_16_cap 0) (by norm_num)
  · exact frontierRiskGapOfBounds_lt c2Risk_512_16_pair (by norm_num)
  · exact frontierRiskGapOfBounds_lt c2Risk_512_16_iid (by norm_num)
  · exact frontierRiskGapOfBounds_lt c2Risk_512_16_triple (by norm_num)
  · exact frontierRiskGapOfBounds_lt c2Risk_512_16_four (by norm_num)
  · exact frontierRiskGapOfBounds_lt (c2Risk_512_64_cap 0) (by norm_num)
  · exact frontierRiskGapOfBounds_lt c2Risk_512_64_pair (by norm_num)
  · exact frontierRiskGapOfBounds_lt c2Bounds_512_64_iid (by norm_num)
  · exact frontierRiskGapOfBounds_lt c2Risk_512_64_triple (by norm_num)
  · exact frontierRiskGapOfBounds_lt c2Risk_512_64_four (by norm_num)
  · exact frontierRiskGapOfBounds_lt (c2Risk_512_256_cap 0) (by norm_num)
  · exact c2Risk_512_256_pair_gap
  · exact independentRiskGap_512_256
  · exact frontierRiskGapOfBounds_lt c2Risk_512_256_triple (by norm_num)
  · exact frontierRiskGapOfBounds_lt c2Risk_512_256_four (by norm_num)

end Paper
