import Paper.FiniteRiskIid

set_option autoImplicit false

namespace Paper

open ScalarRisk

/-- The T=64, n=32 independent-channel upper endpoint rounds to .242418. -/
theorem table4_independent_rounded_upper_32 :
    let m := scalarMass 32 (equalGain 4 64)
    let d := posteriorMean (fun r => (ratEndpointPrior 32 r : ℝ)) m
      (scalarTarget 32) (fun _ => 1 / 2)
    worstError m (scalarTarget 32) d ∈ Set.Ioo 0.2424175 0.2424185 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := independentRiskBounds_32_64
  exact ⟨(by norm_num : (0.2424175 : ℝ) < 0.24241783).trans_le (h₁.trans (h₂.trans h₃)),
    h₄.trans_lt (by norm_num)⟩

end Paper

