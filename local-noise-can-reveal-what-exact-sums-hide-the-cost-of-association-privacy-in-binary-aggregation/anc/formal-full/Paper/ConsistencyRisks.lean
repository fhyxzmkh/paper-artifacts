import Paper.ConsistencyScales

set_option autoImplicit false

namespace Paper

open Filter
open scoped Topology

theorem risks_tendsto_zero_iff_rateTarget {n T : ℕ → ℕ} (δ : ℕ → ℝ) {ε γ B : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hB : 1 ≤ B)
    (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop)
    (hδ : ∀ᶠ j in atTop, δ j ∈ Set.Icc (0 : ℝ) 1) :
    let R := Tendsto (fun j => rateTarget (n j) (T j) (δ j)) atTop (𝓝 0)
    (Tendsto (fun j => optimalCoordinateRisk (n j) (T j) ε (δ j)) atTop (𝓝 0) ↔ R) ∧
      (Tendsto (fun j => optimalRegularJointRisk (n j) (T j) ε (δ j) γ B) atTop (𝓝 0) ↔ R) := by
  obtain ⟨c,C,hc,hC,N,hN,h⟩ := arbitraryTolerance_rate ε γ B hε hγ hγ₁ hB
  have hE : ∀ᶠ j in atTop,
     let r := rateTarget (n j) (T j) (δ j)
     0 ≤ r ∧
       c*r ≤ optimalCoordinateRisk (n j) (T j) ε (δ j) ∧
       optimalCoordinateRisk (n j) (T j) ε (δ j) ≤ C*r ∧
       c*r ≤ optimalRegularJointRisk (n j) (T j) ε (δ j) γ B ∧
       optimalRegularJointRisk (n j) (T j) ε (δ j) γ B ≤ C*r := by
    filter_upwards [hn.eventually (eventually_ge_atTop N),hT.eventually (eventually_ge_atTop N),hδ]
      with j hnj hTj hδj
    have ht : 0 < T j := by omega
    have hJ := (momentOrder_bounds (hN.trans hnj) ht hδj.1 hδj.2).1
    obtain ⟨hjl,hju,hcl,hcu,_⟩ := h (n j) (T j) hnj hTj (δ j) hδj.1 hδj.2
    exact ⟨le_min (by norm_num) (by positivity),hcl,hcu,hjl,hju⟩
  let R (j : ℕ) := rateTarget (n j) (T j) (δ j)
  have hbridge (f : ℕ → ℝ) (hl : ∀ᶠ j in atTop, c*R j ≤ f j) (hu : ∀ᶠ j in atTop, f j ≤ C*R j) :
      Tendsto f atTop (𝓝 0) ↔ Tendsto R atTop (𝓝 0) := by
    have hR₀ : ∀ᶠ j in atTop, 0 ≤ R j := hE.mono fun _ h => h.1
    constructor
    · intro hf
      have hUpper : Tendsto (fun j => f j / c) atTop (𝓝 0) := by
        simpa only [zero_div] using hf.div_const c
      refine squeeze_zero' hR₀ ?_ hUpper
      filter_upwards [hl] with j hj
      exact (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hj)
    · intro hf
      have hUpper : Tendsto (fun j => C * R j) atTop (𝓝 0) := by
        simpa only [mul_zero] using hf.const_mul C
      refine squeeze_zero' ?_ hu hUpper
      filter_upwards [hR₀,hl] with j hj hk
      exact (mul_nonneg hc.le hj).trans hk
  exact ⟨hbridge _ (hE.mono fun _ h => h.2.1) (hE.mono fun _ h => h.2.2.1),
    hbridge _ (hE.mono fun _ h => h.2.2.2.1) (hE.mono fun _ h => h.2.2.2.2)⟩

theorem exactHiding_consistency_iff {n T : ℕ → ℕ} {ε γ B : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hB : 1 ≤ B)
    (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop) :
    let cond := Asymptotics.IsLittleO atTop (fun j => (T j : ℝ)) (fun j => Real.sqrt (n j : ℝ))
    (Tendsto (fun j => optimalCoordinateRisk (n j) (T j) ε 0) atTop (𝓝 0) ↔ cond) ∧
      (Tendsto (fun j => optimalRegularJointRisk (n j) (T j) ε 0 γ B) atTop (𝓝 0) ↔ cond) := by
  have h := risks_tendsto_zero_iff_rateTarget (fun _ => 0) hε hγ hγ₁ hB hn hT
    (Eventually.of_forall fun _ => ⟨le_rfl,zero_le_one⟩)
  exact ⟨h.1.trans (exactRateTarget_tendsto_zero_iff hn),h.2.trans (exactRateTarget_tendsto_zero_iff hn)⟩

theorem superpolynomialTolerance_consistency {n T : ℕ → ℕ} {ε γ B : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hB : 1 ≤ B)
    (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop)
    (hr : Tendsto (aspectRatio n T) atTop (𝓝 0)) :
    let δ (j : ℕ) := consistencyTolerance (n j) (T j)
    (∀ A : ℝ, ∀ᶠ j in atTop, δ j ≤ (n j : ℝ)^(-A)) ∧
      Tendsto (fun j => optimalCoordinateRisk (n j) (T j) ε (δ j)) atTop (𝓝 0) ∧
      Tendsto (fun j => optimalRegularJointRisk (n j) (T j) ε (δ j) γ B) atTop (𝓝 0) := by
  have hP := hT.eventually (eventually_gt_atTop 0)
  have hD : ∀ᶠ j in atTop, consistencyTolerance (n j) (T j) ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hn.eventually (eventually_ge_atTop 1)] with j hj
    exact consistencyTolerance_mem _ _ hj
  have h := risks_tendsto_zero_iff_rateTarget _ hε hγ hγ₁ hB hn hT hD
  have hR := consistencyTolerance_rateTarget_tendsto_zero hn hP hr
  exact ⟨consistencyTolerance_superpolynomial hn hr hP,h.1.mpr hR,h.2.mpr hR⟩

end Paper
