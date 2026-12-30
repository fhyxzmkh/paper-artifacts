import Paper.FiniteRiskC2Gap512
import Paper.FiniteRiskIid1024T64
import Paper.FiniteRiskC2_1024_16_cap
import Paper.FiniteRiskC2_1024_16_pair
import Paper.FiniteRiskC2_1024_16_iid
import Paper.FiniteRiskC2_1024_16_triple
import Paper.FiniteRiskC2_1024_16_four
import Paper.FiniteRiskC2_1024_64_cap
import Paper.FiniteRiskC2_1024_64_pair
import Paper.FiniteRiskC2_1024_64_triple
import Paper.FiniteRiskC2_1024_64_four
import Paper.FiniteRiskC2_1024_256_cap
import Paper.FiniteRiskC2_1024_256_pair
import Paper.FiniteRiskC2_1024_256_triple
import Paper.FiniteRiskC2_1024_256_four

set_option autoImplicit false
set_option maxRecDepth 16384

namespace Paper

open ScalarRisk

/-- The fifteen Appendix C.3 gaps at population size 1024, grouped by dimension. -/
noncomputable def finiteC2RiskGaps_1024 : List ℝ :=
  [
    frontierRiskGapOfBounds (c2Risk_1024_16_cap 0),
    frontierRiskGapOfBounds c2Risk_1024_16_pair,
    frontierRiskGapOfBounds c2Risk_1024_16_iid,
    frontierRiskGapOfBounds c2Risk_1024_16_triple,
    frontierRiskGapOfBounds c2Risk_1024_16_four,
    frontierRiskGapOfBounds (c2Risk_1024_64_cap 0),
    frontierRiskGapOfBounds c2Risk_1024_64_pair,
    (frontierPosteriorRisks 1024 (equalGain 4 64) (ratEndpointPrior 1024)).2 -
      (frontierPosteriorRisks 1024 (equalGain 4 64) (ratEndpointPrior 1024)).1,
    frontierRiskGapOfBounds c2Risk_1024_64_triple,
    frontierRiskGapOfBounds c2Risk_1024_64_four,
    frontierRiskGapOfBounds (c2Risk_1024_256_cap 0),
    frontierRiskGapOfBounds c2Risk_1024_256_pair,
    (frontierPosteriorRisks 1024 (equalGain 4 256) (ratEndpointPrior 1024)).2 -
      (frontierPosteriorRisks 1024 (equalGain 4 256) (ratEndpointPrior 1024)).1,
    frontierRiskGapOfBounds c2Risk_1024_256_triple,
    frontierRiskGapOfBounds c2Risk_1024_256_four
  ]

attribute [local irreducible] frontierRiskGapOfBounds frontierPosteriorRisks

theorem finiteC2RiskGaps_1024_lt {gap : ℝ} (h : gap ∈ finiteC2RiskGaps_1024) :
    gap < 113/10^9 := by
  simp only [finiteC2RiskGaps_1024, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact frontierRiskGapOfBounds_lt (c2Risk_1024_16_cap 0) (by norm_num)
  · exact frontierRiskGapOfBounds_lt c2Risk_1024_16_pair (by norm_num)
  · exact frontierRiskGapOfBounds_lt c2Risk_1024_16_iid (by norm_num)
  · exact frontierRiskGapOfBounds_lt c2Risk_1024_16_triple (by norm_num)
  · exact frontierRiskGapOfBounds_lt c2Risk_1024_16_four (by norm_num)
  · exact frontierRiskGapOfBounds_lt (c2Risk_1024_64_cap 0) (by norm_num)
  · exact frontierRiskGapOfBounds_lt c2Risk_1024_64_pair (by norm_num)
  · exact independentRiskGap_1024_64
  · exact frontierRiskGapOfBounds_lt c2Risk_1024_64_triple (by norm_num)
  · exact frontierRiskGapOfBounds_lt c2Risk_1024_64_four (by norm_num)
  · exact frontierRiskGapOfBounds_lt (c2Risk_1024_256_cap 0) (by norm_num)
  · exact frontierRiskGapOfBounds_lt c2Risk_1024_256_pair (by norm_num)
  · exact independentRiskGap_1024_256
  · exact frontierRiskGapOfBounds_lt c2Risk_1024_256_triple (by norm_num)
  · exact frontierRiskGapOfBounds_lt c2Risk_1024_256_four (by norm_num)

/-- The posterior gap in each of the sixty original configurations of Appendix C.3. -/
noncomputable def finiteC2RiskGaps : List ℝ :=
  finiteC2RiskGaps_32 ++ (finiteC2RiskGaps_128 ++ (finiteC2RiskGaps_512 ++ finiteC2RiskGaps_1024))

theorem finiteC2RiskGaps_length : finiteC2RiskGaps.length = 60 := by
  decide +kernel

theorem finiteC2RiskGaps_lt {gap : ℝ} (h : gap ∈ finiteC2RiskGaps) : gap < 113/10^9 := by
  change gap ∈ finiteC2RiskGaps_32 ++
    (finiteC2RiskGaps_128 ++ (finiteC2RiskGaps_512 ++ finiteC2RiskGaps_1024)) at h
  rcases List.mem_append.mp h with h32 | hrest
  · exact finiteC2RiskGaps_32_lt h32
  rcases List.mem_append.mp hrest with h128 | hrest
  · exact finiteC2RiskGaps_128_lt h128
  rcases List.mem_append.mp hrest with h512 | h1024
  · exact finiteC2RiskGaps_512_lt h512
  · exact finiteC2RiskGaps_1024_lt h1024

private theorem foldMax_lt (xs : List ℝ) {start limit : ℝ} (hStart : start < limit)
    (h : ∀ x ∈ xs, x < limit) : xs.foldl max start < limit := by
  induction xs generalizing start with
  | nil => exact hStart
  | cons a xs ih =>
    simp only [List.foldl_cons]
    exact ih (max_lt_iff.2 ⟨hStart, h a (List.mem_cons_self)⟩)
      (fun x hx => h x (List.mem_cons_of_mem a hx))

/-- The largest of the sixty certified posterior gaps is strictly below the paper's bound. -/
theorem finiteC2RiskGaps_max_lt : finiteC2RiskGaps.foldl max 0 < 113/10^9 :=
  foldMax_lt _ (by norm_num) (fun _ hx => finiteC2RiskGaps_lt hx)

end Paper