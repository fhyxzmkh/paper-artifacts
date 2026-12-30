import Paper.FiniteRiskFrontierBounds
import Paper.FiniteRiskIidGain
import Paper.FiniteRiskRowEvaluator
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

def Iid1024T64Lower : Prop :=
  ((integralEndpointRisk 1024 507073 476351 (10^10) 0 +
    integralEndpointRisk 1024 507073 476351 (10^10) (Fin.last 1024)) * (10^9 : ℕ)) ≥
      2 * (112403678 : ℤ) * (((507073+476351 : ℕ) : ℤ)^1024 * ((1024 : ℤ)*(10^10 : ℕ))^2)

def Iid1024T64Upper : Prop :=
  ∀ r : Fin 1025, r.val ≤ 512 →
    integralEndpointRisk 1024 507073 476351 (10^10) r * (10^9 : ℕ) ≤
      (112403680 : ℤ) * (((507073+476351 : ℕ) : ℤ)^1024 * ((1024 : ℤ)*(10^10 : ℕ))^2)

private theorem rational_1024_64_endpointRisk_half
    (hLower : Iid1024T64Lower) (hUpper : Iid1024T64Upper) :
    (112403676 / 10^9 : ℚ) ≤ ratScalarPosteriorBayesRisk 1024 (ratEndpointPrior 1024) gRef ∧
      ∀ r : Fin 1025, r.val ≤ 512 → ratScalarPosteriorRisk 1024 (ratEndpointPrior 1024) gRef r ≤ (112403682 / 10^9 : ℚ) := by
  refine ratEndpointRisk_bounds_of_integer_tests_on (fun r => r.val ≤ 512) (a := 507073) (b := 476351)
    (s := 10^10) (al := 112403678) (bl := 112403680) (den := 10^9)
    (by decide) (by decide) (by decide) (integralEndpointSum_positive (by decide) (by decide)) ?_ ?_
    (by decide) ?_ ?_ ?_ ?_
  · norm_num [gRef]
  · exact ⟨gRef_unit.1, gRef_unit.2.trans (by norm_num)⟩
  · exact hLower
  · exact hUpper
  · norm_num
  · norm_num


private theorem rational_1024_64_endpointRisk (hLower : Iid1024T64Lower) (hUpper : Iid1024T64Upper) :
    (112403676 / 10^9 : ℚ) ≤ ratScalarPosteriorBayesRisk 1024 (ratEndpointPrior 1024) gRef ∧
      ∀ r, ratScalarPosteriorRisk 1024 (ratEndpointPrior 1024) gRef r ≤ (112403682 / 10^9 : ℚ) :=
  ⟨(rational_1024_64_endpointRisk_half hLower hUpper).1, ratScalarPosteriorRisk_le_of_half (by decide) gRef
    (ratEndpointPrior_reflect 1024) _ (rational_1024_64_endpointRisk_half hLower hUpper).2⟩

/-- The independent-channel entry of Table 4 at n=1024, evaluated at the exact independent-response gain. -/
theorem independentRiskCertificate_1024_64_of_tests (hLower : Iid1024T64Lower) (hUpper : Iid1024T64Upper) :
    let g := equalGain 4 64
    let p r := (ratEndpointPrior 1024 r : ℝ)
    let m := scalarMass 1024 g
    let d := posteriorMean p m (scalarTarget 1024) (fun _ => 1 / 2)
    (0.11240367 : ℝ) ≤ priorError p m (scalarTarget 1024) d ∧
      priorError p m (scalarTarget 1024) d ≤ Rn 1024 g ∧ Rn 1024 g ≤ worstError m (scalarTarget 1024) d ∧
      worstError m (scalarTarget 1024) d ≤ 0.112403705 := by
  obtain ⟨h₀, h₁⟩ := equalGain_bounds (ε := 4) (T := 64) (by norm_num) (by norm_num)
  exact scalarPosteriorCertificate_of_rat (ratEndpointPrior 1024) (ratEndpointPrior_nonneg _)
    (ratEndpointPrior_sum (by decide)) ⟨h₀.le, h₁.le⟩ gRef_unit
    (by norm_num) (by norm_num) gRef_error (e := 9 / 10^9) (by norm_num) (by norm_num)
    (rational_1024_64_endpointRisk hLower hUpper).1 (rational_1024_64_endpointRisk hLower hUpper).2 (by norm_num) (by norm_num)

theorem independentRiskBounds_1024_64_of_tests (hLower : Iid1024T64Lower) (hUpper : Iid1024T64Upper) :
    FrontierRiskBounds 1024 (equalGain 4 64) (ratEndpointPrior 1024) 0.11240367 0.112403705 :=
  independentRiskCertificate_1024_64_of_tests hLower hUpper

end Paper
