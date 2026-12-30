import Paper.FrontierRiskRates

set_option autoImplicit false

namespace Paper

open Filter
open scoped Topology

private theorem logSlope_of_power_bounds {n : ℕ → ℕ} {risk : ℕ → ℝ} {p l u : ℝ}
    (hn : Tendsto n atTop atTop) (hl : 0 < l) (hu : 0 < u)
    (hBounds : ∀ᶠ j in atTop,
      l * (n j : ℝ)^p ≤ risk j ∧ risk j ≤ u * (n j : ℝ)^p) :
    Tendsto (fun j => -Real.log (risk j) / Real.log (n j : ℝ)) atTop (𝓝 (-p)) := by
  have hLog : Tendsto (fun j => Real.log (n j : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hLimit (c : ℝ) :
      Tendsto (fun j => -p - Real.log c / Real.log (n j : ℝ)) atTop (𝓝 (-p)) := by
    have hConst : Tendsto (fun _ : ℕ => -p) atTop (𝓝 (-p)) := tendsto_const_nhds
    have hTerm : Tendsto (fun j => Real.log c / Real.log (n j : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hLog
    simpa only [sub_zero] using hConst.sub hTerm
  have hSqueeze : ∀ᶠ j in atTop,
      -p - Real.log u / Real.log (n j : ℝ) ≤ -Real.log (risk j) / Real.log (n j : ℝ) ∧
      -Real.log (risk j) / Real.log (n j : ℝ) ≤ -p - Real.log l / Real.log (n j : ℝ) := by
    filter_upwards [hn.eventually (eventually_gt_atTop 1), hBounds] with j hj h
    have hN : (1 : ℝ) < n j := by exact_mod_cast hj
    have hN₀ : (0 : ℝ) < n j := zero_lt_one.trans hN
    have hLogPos : 0 < Real.log (n j : ℝ) := Real.log_pos hN
    have hPower : 0 < (n j : ℝ)^p := Real.rpow_pos_of_pos hN₀ _
    have hRiskPos : 0 < risk j := (mul_pos hl hPower).trans_le h.1
    have hLower := Real.log_le_log (mul_pos hl hPower) h.1
    have hUpper := Real.log_le_log hRiskPos h.2
    rw [Real.log_mul hl.ne' hPower.ne', Real.log_rpow hN₀] at hLower
    rw [Real.log_mul hu.ne' hPower.ne', Real.log_rpow hN₀] at hUpper
    have hIdentity (c : ℝ) :
        (-p - Real.log c / Real.log (n j : ℝ)) * Real.log (n j : ℝ) =
          -(Real.log c + p * Real.log (n j : ℝ)) := by
      field_simp [hLogPos.ne']
      ring
    constructor
    · apply (le_div_iff₀ hLogPos).2
      rw [hIdentity]
      linarith only [hUpper]
    · apply (div_le_iff₀ hLogPos).2
      rw [hIdentity]
      linarith only [hLower]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hLimit u) (hLimit l)
    (hSqueeze.mono fun _ h => h.1) (hSqueeze.mono fun _ h => h.2)

/-- Two-sided power bounds give the log-ratio limits at both decoder modes. -/
theorem frontierTolerance_risk_log_slopes {n T : ℕ → ℕ} {ε γ B a b C : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hB : 1 ≤ B)
    (hb : 0 ≤ b) (hC : 2 ≤ C) (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop)
    (hScale : ∀ᶠ j in atTop, (n j : ℝ)^a/C ≤ T j ∧ (T j : ℝ) ≤ C*(n j : ℝ)^a) :
    let δ j := frontierTolerance (n j) b
    let slope := -min 0 (a + min a b - 1)
    Tendsto (fun j => -Real.log (optimalCoordinateRisk (n j) (T j) ε (δ j)) /
      Real.log (n j : ℝ)) atTop (𝓝 slope) ∧
    Tendsto (fun j => -Real.log (optimalRegularJointRisk (n j) (T j) ε (δ j) γ B) /
      Real.log (n j : ℝ)) atTop (𝓝 slope) := by
  obtain ⟨l,u,hl,hu,N,_,hRate⟩ := frontierTolerance_risk_rates hε hγ hγ₁ hB a b C hb hC
  have h := (hn.eventually (eventually_ge_atTop N)).and
    ((hT.eventually (eventually_ge_atTop N)).and hScale)
  exact ⟨logSlope_of_power_bounds hn hl hu (h.mono fun j hj =>
      let r := hRate (n j) (T j) hj.1 hj.2.1 hj.2.2.1 hj.2.2.2
      ⟨r.1,r.2.1⟩),
    logSlope_of_power_bounds hn hl hu (h.mono fun j hj =>
      let r := hRate (n j) (T j) hj.1 hj.2.1 hj.2.2.1 hj.2.2.2
      ⟨r.2.2.1,r.2.2.2⟩)⟩

theorem frontierLogSlope_one_third {n T : ℕ → ℕ} {ε γ B b C : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hB : 1 ≤ B)
    (hb : 0 ≤ b) (hC : 2 ≤ C) (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop)
    (hScale : ∀ᶠ j in atTop,
      (n j : ℝ)^(1/3 : ℝ)/C ≤ T j ∧ (T j : ℝ) ≤ C*(n j : ℝ)^(1/3 : ℝ)) :
    let δ j := frontierTolerance (n j) b
    let slope := 2/3 - min b (1/3 : ℝ)
    Tendsto (fun j => -Real.log (optimalCoordinateRisk (n j) (T j) ε (δ j)) /
      Real.log (n j : ℝ)) atTop (𝓝 slope) ∧
    Tendsto (fun j => -Real.log (optimalRegularJointRisk (n j) (T j) ε (δ j) γ B) /
      Real.log (n j : ℝ)) atTop (𝓝 slope) := by
  simpa only [frontierExponent_one_third, neg_neg, min_comm b (1/3 : ℝ)] using
    frontierTolerance_risk_log_slopes (a := 1/3) hε hγ hγ₁ hB hb hC hn hT hScale

theorem frontierLogSlope_two_thirds {n T : ℕ → ℕ} {ε γ B b C : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hB : 1 ≤ B)
    (hb : 0 ≤ b) (hC : 2 ≤ C) (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop)
    (hScale : ∀ᶠ j in atTop,
      (n j : ℝ)^(2/3 : ℝ)/C ≤ T j ∧ (T j : ℝ) ≤ C*(n j : ℝ)^(2/3 : ℝ)) :
    let δ j := frontierTolerance (n j) b
    let slope := max 0 (1/3-b)
    Tendsto (fun j => -Real.log (optimalCoordinateRisk (n j) (T j) ε (δ j)) /
      Real.log (n j : ℝ)) atTop (𝓝 slope) ∧
    Tendsto (fun j => -Real.log (optimalRegularJointRisk (n j) (T j) ε (δ j) γ B) /
      Real.log (n j : ℝ)) atTop (𝓝 slope) := by
  simpa only [frontierExponent_two_thirds, neg_neg] using
    frontierTolerance_risk_log_slopes (a := 2/3) hε hγ hγ₁ hB hb hC hn hT hScale

end Paper
