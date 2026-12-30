import Paper.FiniteRiskCertificate
import Paper.FiniteRiskIidGain
import Paper.FiniteRiskIid512T64Checks
import Paper.FiniteRiskReflection

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 2048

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

private theorem rational_512_64_endpoint_half :
    (162470480 / 10^9 : ℚ) ≤ ratScalarPosteriorBayesRisk 512 (ratEndpointPrior 512) gRef ∧
      ∀ r : Fin 513, r.val ≤ 256 →
        ratScalarPosteriorRisk 512 (ratEndpointPrior 512) gRef r ≤ (162470488 / 10^9 : ℚ) := by
  refine ratEndpointRisk_bounds_of_integer_tests_on (fun r => r.val ≤ 256) (a := 507073) (b := 476351)
    (s := 10^10) (al := 162470485) (bl := 162470487) (den := 10^9)
    (by decide) (by decide) (by decide) (integralEndpointSum_positive (by decide) (by decide)) ?_ ?_
    (by decide) ?_ ?_ ?_ ?_
  · norm_num [gRef]
  · exact ⟨gRef_unit.1, gRef_unit.2.trans (by norm_num)⟩
  · rw [← fastEndpointRiskStart_eq, ← fastEndpointRiskLast_eq]
    decide +kernel
  · intro r hr
    have ha : 0 < 507073 := by decide
    by_cases h₀ : r.val < 64
    · exact integralEndpointRisk_upper_of_chunk ha (by decide) (by decide) iid512T64_checked_chunk_0 r (by omega) h₀
    by_cases h₁ : r.val < 128
    · exact integralEndpointRisk_upper_of_chunk ha (by decide) (by decide) iid512T64_checked_chunk_64 r (by omega) (by omega)
    by_cases h₂ : r.val < 192
    · exact integralEndpointRisk_upper_of_chunk ha (by decide) (by decide) iid512T64_checked_chunk_128 r (by omega) (by omega)
    by_cases h₃ : r.val < 256
    · exact integralEndpointRisk_upper_of_chunk ha (by decide) (by decide) iid512T64_checked_chunk_192 r (by omega) (by omega)
    exact integralEndpointRisk_upper_of_chunk ha (by decide) (by decide) iid512T64_checked_chunk_256 r (by omega) (by omega)
  · norm_num
  · norm_num


private theorem rational_512_64_endpointRisk :
    (162470480 / 10^9 : ℚ) ≤ ratScalarPosteriorBayesRisk 512 (ratEndpointPrior 512) gRef ∧
      ∀ r, ratScalarPosteriorRisk 512 (ratEndpointPrior 512) gRef r ≤ (162470488 / 10^9 : ℚ) :=
  ⟨rational_512_64_endpoint_half.1, ratScalarPosteriorRisk_le_of_half (by decide) gRef
    (ratEndpointPrior_reflect 512) _ rational_512_64_endpoint_half.2⟩
/-- The independent-channel entry of Table 4 at n=512, evaluated at the exact independent-response gain. -/
theorem independentRiskCertificate_512_64 :
    let g := equalGain 4 64
    let p r := (ratEndpointPrior 512 r : ℝ)
    let m := scalarMass 512 g
    let d := posteriorMean p m (scalarTarget 512) (fun _ => 1 / 2)
    (0.16247047 : ℝ) ≤ priorError p m (scalarTarget 512) d ∧
      priorError p m (scalarTarget 512) d ≤ Rn 512 g ∧ Rn 512 g ≤ worstError m (scalarTarget 512) d ∧
      worstError m (scalarTarget 512) d ≤ 0.162470498 := by
  obtain ⟨h₀, h₁⟩ := equalGain_bounds (ε := 4) (T := 64) (by norm_num) (by norm_num)
  exact scalarPosteriorCertificate_of_rat (ratEndpointPrior 512) (ratEndpointPrior_nonneg _)
    (ratEndpointPrior_sum (by decide)) ⟨h₀.le, h₁.le⟩ gRef_unit
    (by norm_num) (by norm_num) gRef_error (e := 45 / 10^10) (by norm_num) (by norm_num)
    rational_512_64_endpointRisk.1 rational_512_64_endpointRisk.2 (by norm_num) (by norm_num)

theorem table4_independent_rounded_upper_512 :
    let m := scalarMass 512 (equalGain 4 64)
    let d := posteriorMean (fun r => (ratEndpointPrior 512 r : ℝ)) m (scalarTarget 512) (fun _ => 1 / 2)
    worstError m (scalarTarget 512) d ∈ Set.Ioo 0.1624695 0.1624705 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := independentRiskCertificate_512_64
  exact ⟨(by norm_num : (0.1624695 : ℝ) < 0.16247047).trans_le (h₁.trans (h₂.trans h₃)),
    h₄.trans_lt (by norm_num)⟩

end Paper




