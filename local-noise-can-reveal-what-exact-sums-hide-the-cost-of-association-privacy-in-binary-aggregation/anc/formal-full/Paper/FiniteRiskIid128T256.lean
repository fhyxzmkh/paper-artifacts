import Paper.FiniteRiskCertificate
import Paper.FiniteRiskIidGain
import Paper.FiniteRiskRowEvaluator

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

namespace Paper

open ScalarRisk

private def gRef : ℚ := 384 / 49153

private theorem gRef_unit : (gRef : ℝ) ∈ Set.Icc 0 (1 / 2) := by
  norm_num [gRef, Set.mem_Icc]

private theorem gRef_error : |equalGain 4 256 - (gRef : ℝ)| ≤ 2 / 10^12 := by
  rw [abs_sub_le_iff]
  obtain ⟨hLo, hHi⟩ := equalGain_four_twoFiftySix_enclosure
  norm_num [gRef]
  constructor <;> linarith only [hLo, hHi]

private theorem rational_128_256_endpointRisk :
    (248061899 / 10^9 : ℚ) ≤ ratScalarPosteriorBayesRisk 128 (ratEndpointPrior 128) gRef ∧
      ∀ r, ratScalarPosteriorRisk 128 (ratEndpointPrior 128) gRef r ≤ (248061904 / 10^9 : ℚ) := by
  refine ratEndpointRisk_bounds_of_integer_tests (a := 49537) (b := 48769)
    (s := 10^10) (al := 248061900) (bl := 248061903) (den := 10^9)
    (by decide) (by decide) (by decide) (integralEndpointSum_positive (by decide) (by decide)) ?_ ?_
    (by decide) ?_ ?_ ?_ ?_
  · norm_num [gRef]
  · exact ⟨gRef_unit.1, gRef_unit.2.trans (by norm_num)⟩
  · rw [← fastEndpointRiskStart_eq, ← fastEndpointRiskLast_eq]
    decide +kernel
  · exact endpointRiskUpper_of_fastCheck (by decide) (by decide +kernel)
  · norm_num
  · norm_num

/-- Appendix C.2 independent channel at n=128, evaluated at the exact independent-response gain. -/
theorem independentRiskCertificate_128_256 :
    let g := equalGain 4 256
    let p r := (ratEndpointPrior 128 r : ℝ)
    let m := scalarMass 128 g
    let d := posteriorMean p m (scalarTarget 128) (fun _ => 1 / 2)
    (0.248061896 : ℝ) ≤ priorError p m (scalarTarget 128) d ∧
      priorError p m (scalarTarget 128) d ≤ Rn 128 g ∧ Rn 128 g ≤ worstError m (scalarTarget 128) d ∧
      worstError m (scalarTarget 128) d ≤ 0.24806191 := by
  obtain ⟨h₀, h₁⟩ := equalGain_bounds (ε := 4) (T := 256) (by norm_num) (by norm_num)
  exact scalarPosteriorCertificate_of_rat (ratEndpointPrior 128) (ratEndpointPrior_nonneg _)
    (ratEndpointPrior_sum (by decide)) ⟨h₀.le, h₁.le⟩ gRef_unit
    (by norm_num) (by norm_num) gRef_error (e := 2 / 10^9) (by norm_num) (by norm_num)
    rational_128_256_endpointRisk.1 rational_128_256_endpointRisk.2 (by norm_num) (by norm_num)

end Paper
