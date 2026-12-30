import Paper.OneRowSmoothing
import Paper.ProductFairAux
import Paper.UpperOrder

set_option autoImplicit false

namespace Paper

open scoped BigOperators

variable {m T : ℕ}

/-- The pure mask and its matching product have the common fair fraction used
in the one-row comparison, even when different other users use different laws. -/
theorem matching_product_one_row_smoothing (q : MaskLaw T) {ε : ℝ} (hε : 0 < ε)
    (hPriv : PureLDP q.channel ε) (μ : Fin T → ℝ) (hμ : ∀ t, 0 ≤ μ t ∧ μ t ≤ 1)
    (hCal : Calibrated q.channel μ) (a : FeedbackRule (m + 1) T)
    (i : Fin (m + 1)) (r : Fin (m + 1) → MaskLaw T)
    (hr : ∀ j, r j = q ∨ r j = productMask μ hμ) :
    TV (independentMaskTranscriptMass (Function.update r i q) a)
      (independentMaskTranscriptMass (Function.update r i (productMask μ hμ)) a) ≤
        Real.sqrt (smoothingEnergy (m + 1) (1 / Real.exp ε) q (productMask μ hμ)) / 2 := by
  classical
  let β := 1 / Real.exp ε
  have hβ : β ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by unfold β; positivity, (div_le_one (Real.exp_pos ε)).2 (Real.one_le_exp_iff.mpr hε.le)⟩
  obtain ⟨s, hs⟩ := mask_of_pure_has_uniform_component q ε hε hPriv
  have hqAux := uniform_row_mixture_has_fairAux q s β hβ hs
  have hpAux := productMask_has_fairAux q ε hε hPriv μ hμ
    (fun t => ((q.channel_calibrated_iff μ).1 hCal t).2)
  have hAux (j : Fin m) : Nonempty (FairAuxOf (r (i.succAbove j)) β) := by
    rcases hr (i.succAbove j) with hRow | hRow
    · rw [hRow]
      exact hqAux
    · rw [hRow]
      exact hpAux
  exact oneRow_feedback_smoothing q (productMask μ hμ) i
    (fun j => Classical.choice (hAux j)) a

theorem calibrated_mask_feedback_growth {n h : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (q : MaskLaw T) {μ : Fin T → ℝ} (hPriv : PureLDP q.channel ε) (hCal : Calibrated q.channel μ)
    (hm : ∀ I : Finset (Fin T), I.card ≤ h → q.moment I = ∏ t ∈ I, μ t) :
    Dfb q n ≤ smoothingConstant ε * (n : ℝ) *
      ((smoothingConstant ε / n)^(((h : ℝ)+1)/2) + Real.exp (-smoothingDecay ε * n)) := by
  let hμ (t : Fin T) : 0 ≤ μ t ∧ μ t ≤ 1 := ScalarRisk.calibrated_gain_mem_Icc hCal t
  apply productMask_feedback_growth_from_one_row hn hε q hμ hPriv hCal hm
  cases n with
  | zero => omega
  | succ m => exact matching_product_one_row_smoothing q hε hPriv μ hμ hCal

theorem calibrated_mask_fixed_feedback_order {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n T : ℕ, 2 ≤ n → ∀ (q : MaskLaw T) (μ : Fin T → ℝ),
      PureLDP q.channel ε → Calibrated q.channel μ →
      (∀ I : Finset (Fin T), I.card ≤ k → q.moment I = ∏ t ∈ I, μ t) →
      Dfb q n ≤ C * (n : ℝ)^((1 - (k : ℝ)) / 2) := by
  obtain ⟨C, hC, hBound⟩ := productMask_feedback_fixed_order_from_one_row hε k
  refine ⟨C, hC, ?_⟩
  intro n T hn q μ hPriv hCal hm
  let hμ (t : Fin T) : 0 ≤ μ t ∧ μ t ≤ 1 := ScalarRisk.calibrated_gain_mem_Icc hCal t
  apply hBound n T hn q μ hμ hPriv hCal hm
  cases n with
  | zero => omega
  | succ m => exact matching_product_one_row_smoothing q hε hPriv μ hμ hCal

/-- Upper bounds for both risks in Theorem 1, with a single mask that meets the
feedback tolerance. The constants are chosen before n,T and the tolerance. -/
theorem arbitraryTolerance_upper {ε γ B : ℝ} (hε : 0 < ε) (hγ : γ ≤ 1) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ n T : ℕ, N ≤ n → N ≤ T → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        optimalRegularJointRisk n T ε δ γ B ≤ C * rateTarget n T δ ∧
        optimalCoordinateRisk n T ε δ ≤ C * rateTarget n T δ ∧
        ∃ q : MaskLaw T, PureLDP q.channel ε ∧ (∃ μ, Calibrated q.channel μ) ∧
          Regular q.channel γ B ∧ Dfb q n ≤ δ ∧
          jointRisk n q.channel ≤ C * rateTarget n T δ ∧
          coordinateRisk n q.channel ≤ C * rateTarget n T δ := by
  classical
  obtain ⟨N, hN, hTolerance⟩ := growing_order_expression_le_tolerance
    (smoothingConstant_pos ε) (smoothingDecay_pos ε)
  let C := uniformRateUpperConstant ε
  refine ⟨C, uniformRateUpperConstant_pos ε, N, hN, ?_⟩
  intro n T hn hT δ hδ₀ hδ₁
  have hn₂ : 2 ≤ n := hN.trans hn
  have hT₀ : 0 < T := by omega
  have hwitness :
      ∃ q : MaskLaw T, PureLDP q.channel ε ∧ (∃ μ, Calibrated q.channel μ) ∧
        Regular q.channel γ B ∧ Dfb q n ≤ δ ∧
        jointRisk n q.channel ≤ C * rateTarget n T δ ∧
        coordinateRisk n q.channel ≤ C * rateTarget n T δ := by
    by_cases hsat : 1/16 ≤ (T : ℝ) * momentOrder n T δ / n
    · exact saturated_feedback_upper n hT₀ hε hδ₀ hγ hB hsat
    have hs := lt_of_not_ge hsat
    by_cases hEq : upperOrder n T δ = T
    · exact upperOrder_full_feedback_upper hn₂ hT₀ hε hδ₀ hδ₁ hγ hB hs hEq
    obtain ⟨hh, hle, _⟩ := upperOrder_bounds hn₂ hT₀ hδ₀ hδ₁
    have hlt : upperOrder n T δ < T := lt_of_le_of_ne hle hEq
    let α := extensionBudgetFraction ε
    let h := upperOrder n T δ
    let μ : Fin T → ℝ := fun _ => extensionGain T h α
    obtain ⟨q, hp, hc, hm, _⟩ := exists_uniform_private_mask hT₀ hh hε
    have hCal : Calibrated q.channel μ := hc
    have hMom (I : Finset (Fin T)) (hI : I.card ≤ h) : q.moment I = ∏ t ∈ I, μ t := by
      simp only [μ, Finset.prod_const]
      exact hm I hI
    have hD : Dfb q n ≤ δ :=
      (calibrated_mask_feedback_growth hn₂ hε q hp hCal hMom).trans
        (hTolerance n T hn hT₀ δ hδ₀ hδ₁ hs hlt)
    have hRisk := upperOrder_small_risks hn₂ hT₀ hε hδ₀ hδ₁ hs hCal
    exact ⟨q, hp, ⟨μ, hCal⟩, q.channel_regular hγ hB, hD, hRisk.1, hRisk.2⟩
  obtain ⟨q, hp, hc, hr, hd, hj, hk⟩ := hwitness
  have hOpt := optimalRisk_bounds_of_feedback_mask hT₀ hp hc hr hd
  exact ⟨hOpt.1.trans hj, hOpt.2.trans hk, q, hp, hc, hr, hd, hj, hk⟩

end Paper
