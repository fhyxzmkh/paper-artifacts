import Paper.FiniteRiskC2_128_16_cap
import Paper.FiniteRiskC2_128_16_four
import Paper.FiniteRiskC2_128_16_iid
import Paper.FiniteRiskC2_128_16_pair
import Paper.FiniteRiskC2_128_16_triple
import Paper.FiniteRiskC2_128_256_cap
import Paper.FiniteRiskC2_128_256_four
import Paper.FiniteRiskC2_128_256_pair
import Paper.FiniteRiskC2_128_256_triple
import Paper.FiniteRiskC2_32_16_cap
import Paper.FiniteRiskC2_32_16_four
import Paper.FiniteRiskC2_32_16_pair
import Paper.FiniteRiskC2_32_16_triple
import Paper.FiniteRiskC2_32_256_cap
import Paper.FiniteRiskC2_32_256_four
import Paper.FiniteRiskC2_32_256_pair
import Paper.FiniteRiskC2_32_256_triple
import Paper.FiniteRiskIid
import Paper.FiniteRiskIid128
import Paper.FiniteRiskIid128T256
import Paper.FiniteRiskOrder2Table4
import Paper.FiniteRiskOrder3Table4
import Paper.FiniteRiskOrder4Table4
import Paper.FiniteRiskTable4Cap128
import Paper.FiniteRiskTable4Four128
import Paper.FiniteRiskTable4Pair128
import Paper.FiniteRiskTable4Triple128
import Paper.FiniteRiskThreshold
import Paper.FiniteRiskFrontierBounds

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

namespace Paper

open ScalarRisk

/-- Extract the actual posterior risk gap associated with a finite risk sandwich. -/
noncomputable def frontierRiskGapOfBounds {n : ℕ} {g lo hi : ℝ}
    {p : Fin (n+1) → ℚ} (_ : FrontierRiskBounds n g p lo hi) : ℝ :=
  (frontierPosteriorRisks n g p).2 - (frontierPosteriorRisks n g p).1

theorem frontierRiskGapOfBounds_lt {n : ℕ} {g lo hi bound : ℝ} {p : Fin (n+1) → ℚ}
    (h : FrontierRiskBounds n g p lo hi) (hb : hi-lo < bound) :
    frontierRiskGapOfBounds h < bound :=
  frontierRisk_gap h hb

private theorem c2LowerPopulationBounds_29 :
    FrontierRiskBounds 32 (equalGain 4 16) (ratEndpointPrior 32) 0.16245158 0.16245161 :=
  independentRiskBounds_32_16

private theorem c2LowerPopulationBounds_47 :
    FrontierRiskBounds 32 ((tableThresholdMask 64 4 39).gain 0) (table4_threshold_prior_32) 0.10063584 0.10063587 :=
  table4_threshold_RiskCertificate_32 0

private theorem c2LowerPopulationBounds_49 :
    FrontierRiskBounds 32 (equalGain 4 64) (ratEndpointPrior 32) 0.24241783 0.24241787 :=
  independentRiskBounds_32_64

private theorem c2LowerPopulationBounds_54 :
    FrontierRiskBounds 128 (equalGain 4 64) (ratEndpointPrior 128) 0.22202608 0.22202612 :=
  table4_independentRiskCertificate_128

private theorem c2LowerPopulationBounds_69 :
    FrontierRiskBounds 32 (equalGain 4 256) (ratEndpointPrior 32) 0.24951264 0.24951268 :=
  independentRiskBounds_32_256

private theorem c2LowerPopulationBounds_74 :
    FrontierRiskBounds 128 (equalGain 4 256) (ratEndpointPrior 128) 0.248061896 0.24806191 :=
  independentRiskCertificate_128_256

/-- The fifteen Appendix C.2 gaps at population size 32, grouped by the three dimensions. -/
noncomputable def finiteC2RiskGaps_32 : List ℝ :=
  [
    frontierRiskGapOfBounds (c2Risk_32_16_cap 0),
    frontierRiskGapOfBounds c2Risk_32_16_pair,
    frontierRiskGapOfBounds c2LowerPopulationBounds_29,
    frontierRiskGapOfBounds c2Risk_32_16_triple,
    frontierRiskGapOfBounds c2Risk_32_16_four,
    frontierRiskGapOfBounds c2LowerPopulationBounds_47,
    frontierRiskGapOfBounds table4_order2_risk_32,
    frontierRiskGapOfBounds c2LowerPopulationBounds_49,
    frontierRiskGapOfBounds table4_order3_risk_32,
    frontierRiskGapOfBounds table4_order4_risk_32,
    frontierRiskGapOfBounds (c2Risk_32_256_cap 0),
    frontierRiskGapOfBounds c2Risk_32_256_pair,
    frontierRiskGapOfBounds c2LowerPopulationBounds_69,
    frontierRiskGapOfBounds c2Risk_32_256_triple,
    frontierRiskGapOfBounds c2Risk_32_256_four
  ]

attribute [local irreducible] frontierRiskGapOfBounds

theorem finiteC2RiskGaps_32_lt {gap : ℝ} (h : gap ∈ finiteC2RiskGaps_32) :
    gap < 113/10^9 := by
  simp only [finiteC2RiskGaps_32, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact frontierRiskGapOfBounds_lt (c2Risk_32_16_cap 0) (by norm_num)
  · exact frontierRiskGapOfBounds_lt c2Risk_32_16_pair (by norm_num)
  · exact frontierRiskGapOfBounds_lt c2LowerPopulationBounds_29 (by norm_num)
  · exact frontierRiskGapOfBounds_lt c2Risk_32_16_triple (by norm_num)
  · exact frontierRiskGapOfBounds_lt c2Risk_32_16_four (by norm_num)
  · exact frontierRiskGapOfBounds_lt c2LowerPopulationBounds_47 (by norm_num)
  · exact frontierRiskGapOfBounds_lt table4_order2_risk_32 (by norm_num)
  · exact frontierRiskGapOfBounds_lt c2LowerPopulationBounds_49 (by norm_num)
  · exact frontierRiskGapOfBounds_lt table4_order3_risk_32 (by norm_num)
  · exact frontierRiskGapOfBounds_lt table4_order4_risk_32 (by norm_num)
  · exact frontierRiskGapOfBounds_lt (c2Risk_32_256_cap 0) (by norm_num)
  · exact frontierRiskGapOfBounds_lt c2Risk_32_256_pair (by norm_num)
  · exact frontierRiskGapOfBounds_lt c2LowerPopulationBounds_69 (by norm_num)
  · exact frontierRiskGapOfBounds_lt c2Risk_32_256_triple (by norm_num)
  · exact frontierRiskGapOfBounds_lt c2Risk_32_256_four (by norm_num)

/-- The fifteen Appendix C.2 gaps at population size 128, grouped by the three dimensions. -/
noncomputable def finiteC2RiskGaps_128 : List ℝ :=
  [
    frontierRiskGapOfBounds (c2Risk_128_16_cap 0),
    frontierRiskGapOfBounds c2Risk_128_16_pair,
    frontierRiskGapOfBounds c2Risk_128_16_iid,
    frontierRiskGapOfBounds c2Risk_128_16_triple,
    frontierRiskGapOfBounds c2Risk_128_16_four,
    frontierRiskGapOfBounds (table4_cap_risk_128 0),
    frontierRiskGapOfBounds table4_pair_risk_128,
    frontierRiskGapOfBounds c2LowerPopulationBounds_54,
    frontierRiskGapOfBounds table4_triple_risk_128,
    frontierRiskGapOfBounds table4_four_risk_128,
    frontierRiskGapOfBounds (c2Risk_128_256_cap 0),
    frontierRiskGapOfBounds c2Risk_128_256_pair,
    frontierRiskGapOfBounds c2LowerPopulationBounds_74,
    frontierRiskGapOfBounds c2Risk_128_256_triple,
    frontierRiskGapOfBounds c2Risk_128_256_four
  ]

theorem finiteC2RiskGaps_128_lt {gap : ℝ} (h : gap ∈ finiteC2RiskGaps_128) :
    gap < 113/10^9 := by
  simp only [finiteC2RiskGaps_128, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact frontierRiskGapOfBounds_lt (c2Risk_128_16_cap 0) (by norm_num)
  · exact frontierRiskGapOfBounds_lt c2Risk_128_16_pair (by norm_num)
  · exact frontierRiskGapOfBounds_lt c2Risk_128_16_iid (by norm_num)
  · exact frontierRiskGapOfBounds_lt c2Risk_128_16_triple (by norm_num)
  · exact frontierRiskGapOfBounds_lt c2Risk_128_16_four (by norm_num)
  · exact frontierRiskGapOfBounds_lt (table4_cap_risk_128 0) (by norm_num)
  · exact frontierRiskGapOfBounds_lt table4_pair_risk_128 (by norm_num)
  · exact frontierRiskGapOfBounds_lt c2LowerPopulationBounds_54 (by norm_num)
  · exact frontierRiskGapOfBounds_lt table4_triple_risk_128 (by norm_num)
  · exact frontierRiskGapOfBounds_lt table4_four_risk_128 (by norm_num)
  · exact frontierRiskGapOfBounds_lt (c2Risk_128_256_cap 0) (by norm_num)
  · exact frontierRiskGapOfBounds_lt c2Risk_128_256_pair (by norm_num)
  · exact frontierRiskGapOfBounds_lt c2LowerPopulationBounds_74 (by norm_num)
  · exact frontierRiskGapOfBounds_lt c2Risk_128_256_triple (by norm_num)
  · exact frontierRiskGapOfBounds_lt c2Risk_128_256_four (by norm_num)

end Paper
