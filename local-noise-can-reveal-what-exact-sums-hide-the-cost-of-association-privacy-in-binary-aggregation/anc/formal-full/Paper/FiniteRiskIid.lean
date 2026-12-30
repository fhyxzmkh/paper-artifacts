import Paper.FiniteRiskCertificate
import Paper.FiniteRiskIidGain

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace Paper

open ScalarRisk

private def iidEndpointRiskBounds (n T : ℕ) (lo hi : ℝ) : Prop :=
  let π r := (ratEndpointPrior n r : ℝ)
  let m := scalarMass n (equalGain 4 T)
  let θ := scalarTarget n
  let d := posteriorMean π m θ (fun _ => 1 / 2)
  lo ≤ priorError π m θ d ∧ priorError π m θ d ≤ Rn n (equalGain 4 T) ∧
    Rn n (equalGain 4 T) ≤ worstError m θ d ∧ worstError m θ d ≤ hi

private theorem iidEndpointRiskBounds_of_rat {n T : ℕ} (hn : 0 < n) (hT : 0 < T)
    {g₀ a b : ℚ} {δ e lo hi : ℝ}
    (hg₀ : (g₀ : ℝ) ∈ Set.Icc 0 (1 / 2))
    (hδ : 0 ≤ δ) (hδ₁ : 0 < 1 - 2 * δ) (hGain : |equalGain 4 T - (g₀ : ℝ)| ≤ δ)
    (he : 0 ≤ e) (hWidth : (1 + 2 * δ)^n ≤ (1 - 2 * δ)^n + e * (1 - 2 * δ)^n)
    (ha : a ≤ ratScalarPosteriorBayesRisk n (ratEndpointPrior n) g₀)
    (hb : ∀ r, ratScalarPosteriorRisk n (ratEndpointPrior n) g₀ r ≤ b)
    (hlo : lo ≤ (1 - 2 * δ)^n * (a : ℝ))
    (hhi : (1 + 2 * δ)^n * ((b : ℝ) + 2 * e) ≤ hi) :
    iidEndpointRiskBounds n T lo hi := by
  obtain ⟨h₀, h₁⟩ := equalGain_bounds (ε := 4) (by norm_num) hT
  exact scalarPosteriorCertificate_of_rat (ratEndpointPrior n) (ratEndpointPrior_nonneg _)
    (ratEndpointPrior_sum hn.ne') ⟨h₀.le, h₁.le⟩ hg₀ hδ hδ₁ hGain he hWidth ha hb hlo hhi

private def gainSixteenReference : ℚ := 53840 / 432961
private def gainSixtyFourReference : ℚ := 15361 / 491712
private def gainTwoFiftySixReference : ℚ := 384 / 49153

private theorem gainSixteen_reference :
    |equalGain 4 16 - (gainSixteenReference : ℝ)| ≤ 2 / 10^12 := by
  rw [abs_sub_le_iff]
  obtain ⟨hLo, hHi⟩ := equalGain_four_sixteen_enclosure
  norm_num [gainSixteenReference]
  constructor <;> linarith only [hLo, hHi]

private theorem gainSixtyFour_reference :
    |equalGain 4 64 - (gainSixtyFourReference : ℝ)| ≤ 2 / 10^12 := by
  rw [abs_sub_le_iff]
  obtain ⟨hLo, hHi⟩ := equalGain_four_sixtyFour_enclosure
  norm_num [gainSixtyFourReference]
  constructor <;> linarith only [hLo, hHi]

private theorem gainTwoFiftySix_reference :
    |equalGain 4 256 - (gainTwoFiftySixReference : ℝ)| ≤ 2 / 10^12 := by
  rw [abs_sub_le_iff]
  obtain ⟨hLo, hHi⟩ := equalGain_four_twoFiftySix_enclosure
  norm_num [gainTwoFiftySixReference]
  constructor <;> linarith only [hLo, hHi]

/-- Appendix C.2 independent channel at T=16 and n=32, with the exact channel gain. -/
theorem independentRiskBounds_32_16 : iidEndpointRiskBounds 32 16 0.16245158 0.16245161 := by
  refine iidEndpointRiskBounds_of_rat (by decide) (by decide)
    (a := 162451585 / 10^9) (b := 162451605 / 10^9) (e := 1 / 10^9)
    ?_ (by norm_num) (by norm_num) gainSixteen_reference (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
  · norm_num [gainSixteenReference, Set.mem_Icc]
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num

/-- The independent-channel entry of Table 4 at n=32, evaluated at tanh(1/32). -/
theorem independentRiskBounds_32_64 : iidEndpointRiskBounds 32 64 0.24241783 0.24241787 := by
  refine iidEndpointRiskBounds_of_rat (by decide) (by decide)
    (a := 24241784 / 10^8) (b := 24241786 / 10^8) (e := 1 / 10^9)
    ?_ (by norm_num) (by norm_num) gainSixtyFour_reference (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
  · norm_num [gainSixtyFourReference, Set.mem_Icc]
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num

/-- Appendix C.2 independent channel at T=256 and n=32, with the exact channel gain. -/
theorem independentRiskBounds_32_256 : iidEndpointRiskBounds 32 256 0.24951264 0.24951268 := by
  refine iidEndpointRiskBounds_of_rat (by decide) (by decide)
    (a := 24951265 / 10^8) (b := 24951267 / 10^8) (e := 1 / 10^9)
    ?_ (by norm_num) (by norm_num) gainTwoFiftySix_reference (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
  · norm_num [gainTwoFiftySixReference, Set.mem_Icc]
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num

end Paper

