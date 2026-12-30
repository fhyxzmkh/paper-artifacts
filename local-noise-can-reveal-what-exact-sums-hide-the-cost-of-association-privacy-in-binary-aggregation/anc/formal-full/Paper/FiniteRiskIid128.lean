import Paper.FiniteRiskCertificate
import Paper.FiniteRiskIidGain
import Paper.FiniteRiskRowEvaluator

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

namespace Paper

open ScalarRisk

private def gRef : ℚ := 15361 / 491712

private theorem gRef_unit : (gRef : ℝ) ∈ Set.Icc 0 (1 / 2) := by
  norm_num [gRef, Set.mem_Icc]

private theorem gRef_error : |equalGain 4 64 - (gRef : ℝ)| ≤ 2 / 10^12 := by
  rw [abs_sub_le_iff]
  obtain ⟨hLo, hHi⟩ := equalGain_four_sixtyFour_enclosure
  norm_num [gRef]
  constructor <;> linarith only [hLo, hHi]

private theorem rational_128_64_endpointRisk :
    (22202609 / 10^8 : ℚ) ≤ ratScalarPosteriorBayesRisk 128 (ratEndpointPrior 128) gRef ∧
      ∀ r, ratScalarPosteriorRisk 128 (ratEndpointPrior 128) gRef r ≤ (22202610 / 10^8 : ℚ) := by
  refine ratEndpointRisk_bounds_of_integer_tests (a := 507073) (b := 476351)
    (s := 10^10) (al := 222026095) (bl := 222026099) (den := 10^9)
    (by decide) (by decide) (by decide) (integralEndpointSum_positive (by decide) (by decide)) ?_ ?_
    (by decide) ?_ ?_ ?_ ?_
  · norm_num [gRef]
  · exact ⟨gRef_unit.1, gRef_unit.2.trans (by norm_num)⟩
  · rw [← fastEndpointRiskStart_eq, ← fastEndpointRiskLast_eq]
    decide +kernel
  · exact endpointRiskUpper_of_fastCheck (by decide) (by decide +kernel)
  · norm_num
  · norm_num

/-- The independent-channel entry of Table 4 at n=128, evaluated at tanh(1/32). -/
theorem table4_independentRiskCertificate_128 :
    let g := equalGain 4 64
    let p r := (ratEndpointPrior 128 r : ℝ)
    let m := scalarMass 128 g
    let d := posteriorMean p m (scalarTarget 128) (fun _ => 1 / 2)
    (0.22202608 : ℝ) ≤ priorError p m (scalarTarget 128) d ∧
      priorError p m (scalarTarget 128) d ≤ Rn 128 g ∧ Rn 128 g ≤ worstError m (scalarTarget 128) d ∧
      worstError m (scalarTarget 128) d ≤ 0.22202612 := by
  obtain ⟨h₀, h₁⟩ := equalGain_bounds (ε := 4) (T := 64) (by norm_num) (by norm_num)
  exact scalarPosteriorCertificate_of_rat (ratEndpointPrior 128) (ratEndpointPrior_nonneg _)
    (ratEndpointPrior_sum (by decide)) ⟨h₀.le, h₁.le⟩ gRef_unit
    (by norm_num) (by norm_num) gRef_error (e := 2 / 10^9) (by norm_num) (by norm_num)
    rational_128_64_endpointRisk.1 rational_128_64_endpointRisk.2 (by norm_num) (by norm_num)

theorem table4_independent_rounded_upper_128 :
    let m := scalarMass 128 (equalGain 4 64)
    let d := posteriorMean (fun r => (ratEndpointPrior 128 r : ℝ)) m (scalarTarget 128) (fun _ => 1 / 2)
    worstError m (scalarTarget 128) d ∈ Set.Ioo 0.2220255 0.2220265 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := table4_independentRiskCertificate_128
  exact ⟨(by norm_num : (0.2220255 : ℝ) < 0.22202608).trans_le (h₁.trans (h₂.trans h₃)),
    h₄.trans_lt (by norm_num)⟩

end Paper

