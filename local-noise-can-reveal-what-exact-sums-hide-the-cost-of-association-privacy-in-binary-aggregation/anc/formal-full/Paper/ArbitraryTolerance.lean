import Paper.ArbitraryUpper
import Paper.BoundedOrderRateLower
import Paper.LargeOrderRateLower
import Paper.MomentExtraction

set_option autoImplicit false

namespace Paper

/-- Theorem 1. Both minimax rates use the original tolerance and the upper
bound is attained by a public-feedback feasible mask. -/
theorem arbitraryTolerance_rate (ε γ B : ℝ) : ArbitraryToleranceTarget ε γ B := by
  intro hε hγ hγ₁ hB
  obtain ⟨U,hU,NU,hNU,hUpper⟩ := arbitraryTolerance_upper hε hγ₁ hB
  obtain ⟨c₁,hc₁,N₁,hN₁,hSmall⟩ := boundedOrder_rate_lower ε
  obtain ⟨K,hK,hMom⟩ := quantitative_moment_extraction ε
  have hRaw (T n h : ℕ) (hh : 2 ≤ h) (hhT : h ≤ T) (hTn : T ≤ n) (he : Even h)
      (Q : Channel T) (μ : Fin T → ℝ) (hμ : ∀ t, 0 ≤ μ t ∧ μ t ≤ 1)
      (hQ : PureLDP Q ε) (hcal : Calibrated Q μ) (hD : D Q n ≤ 1/8) :
      |(∑ u, (averagedMask Q).weight u*(normalizedSignSum u)^h) -
          (∑ u, (productMask μ hμ).weight u*(normalizedSignSum u)^h)| ≤
      K^h*(h : ℝ)^(10*h : ℕ) *
        ((n : ℝ)^((h : ℝ)/2-1)*D Q n + (n : ℝ)^(-(31 : ℝ)*(h : ℝ))) :=
    (hMom T n h hh hhT hTn Q μ hQ hcal hD).2 he
  obtain ⟨c₂,hc₂,N₂,hN₂,hLarge⟩ := largeOrder_rate_lower_of_moment_extraction ε γ B hε hγ hγ₁ hK hRaw
  let c := min c₁ c₂
  let N := max NU (max N₁ N₂)
  refine ⟨c,U,lt_min hc₁ hc₂,hU,N,by dsimp [N]; omega,?_⟩
  intro n T hn hT δ hδ₀ hδ₁
  have hn₂ : 2 ≤ n := by dsimp [N] at hn; omega
  have hT₀ : 0 < T := by dsimp [N] at hT; omega
  have hr : 0 ≤ rateTarget n T δ := by
    have hJ := (momentOrder_bounds hn₂ hT₀ hδ₀ hδ₁).1
    exact le_min (by norm_num) (by positivity)
  obtain ⟨huJ,huC,hw⟩ := hUpper n T (by dsimp [N] at hn; omega) (by dsimp [N] at hT; omega) δ hδ₀ hδ₁
  have hpoint (Q : Channel T) (μ : Fin T → ℝ)
      (hQ : PureLDP Q ε) (hcal : Calibrated Q μ) (hD : D Q n ≤ δ) :
      (Regular Q γ B → c * rateTarget n T δ ≤ jointRisk n Q) ∧
        c * rateTarget n T δ ≤ coordinateRisk n Q := by
    by_cases h : momentOrder n T δ ≤ 256 ∨ n ≤ T
    · obtain ⟨hj,hcoord⟩ := hSmall n T (by dsimp [N] at hn; omega) (by dsimp [N] at hT; omega)
        δ h Q hQ
      have hh := mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) hr
      exact ⟨fun _ => hh.trans hj, hh.trans hcoord⟩
    · have hJl : 256 < momentOrder n T δ := lt_of_not_ge (fun hJ => h (Or.inl hJ))
      have hTn : T ≤ n := (Nat.lt_of_not_ge (fun hnT => h (Or.inr hnT))).le
      obtain ⟨hj,hcoord⟩ := hLarge n T (by dsimp [N] at hn; omega) (by dsimp [N] at hT; omega)
        hTn δ hδ₀ hδ₁ hJl.le Q μ hQ hcal hD
      have hh := mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) hr
      exact ⟨fun hs => hh.trans (hj hs), hh.trans hcoord⟩
  refine ⟨?_,huJ,?_,huC,hw⟩
  · apply le_csInf ((admissibleRegularChannels_nonempty n hε hT₀ hδ₀ hγ₁ hB).image _)
    rintro _ ⟨Q, ⟨⟨hPriv, ⟨μ,hcal⟩, hLeak⟩, hReg⟩, rfl⟩
    exact (hpoint Q μ hPriv hcal hLeak).1 hReg
  · apply le_csInf ((admissibleChannels_nonempty n hε hT₀ hδ₀).image _)
    rintro _ ⟨Q, ⟨hPriv, ⟨μ,hcal⟩, hLeak⟩, rfl⟩
    exact (hpoint Q μ hPriv hcal hLeak).2

/-- Coordinatewise part of Theorem 1, with constants depending on ε alone. -/
theorem arbitraryTolerance_coordinate_rate {ε : ℝ} (hε : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∃ N : ℕ, 2 ≤ N ∧ ∀ n T : ℕ, N ≤ n → N ≤ T → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        c * rateTarget n T δ ≤ optimalCoordinateRisk n T ε δ ∧
        optimalCoordinateRisk n T ε δ ≤ C * rateTarget n T δ ∧
        ∃ q : MaskLaw T, PureLDP q.channel ε ∧ (∃ μ, Calibrated q.channel μ) ∧
          Dfb q n ≤ δ ∧ coordinateRisk n q.channel ≤ C * rateTarget n T δ := by
  obtain ⟨c,C,hc,hC,N,hN,h⟩ := arbitraryTolerance_rate ε 1 1 hε (by norm_num) le_rfl le_rfl
  refine ⟨c,C,hc,hC,N,hN,?_⟩
  intro n T hn hT δ hδ₀ hδ₁
  obtain ⟨_,_,hl,hu,q,hp,hcal,_,hD,_,hr⟩ := h n T hn hT δ hδ₀ hδ₁
  exact ⟨hl,hu,q,hp,hcal,hD,hr⟩

end Paper
