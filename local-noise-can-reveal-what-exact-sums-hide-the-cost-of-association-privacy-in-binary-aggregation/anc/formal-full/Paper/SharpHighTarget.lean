import Paper.SharpHighLimit
import Paper.SharpMaskSequence
import Paper.GaussianGainUpper

set_option autoImplicit false

namespace Paper

open Filter
open scoped Topology

theorem sharpHigh_all_allowed_lower {n T : ℕ → ℕ} {ε γ B : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) {k : ℕ} (hk : 0 < k)
    (hTpos : ∀ j, 0 < T j) (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop)
    (hr : Tendsto (aspectRatio n T) atTop (𝓝 0))
    (mode : DecoderMode) (Q : ∀ j, Channel (T j))
    (hQ : ∀ j, mode.admissible (Q j) ε γ B)
    (hD : StaticOrderTarget k n (fun j => D (Q j) (n j))) :
    ((1 / (4*(gaussianMomentValue ε k)^2) : ℝ) : EReal) ≤
      liminf (fun j => ((((n j : ℝ)/T j)*mode.risk (n j) (Q j) : ℝ) : EReal)) atTop := by
  choose μ hC using fun j => (hQ j).2.1
  have hLeak (hk₂ : 2 ≤ k) : Asymptotics.IsLittleO atTop
      (fun j => D (Q j) (n j)) (fun j => (n j : ℝ)^(1-(k : ℝ)/2)) := by
    rcases hD with h | h
    · omega
    · exact h.2
  have hM := (gaussianMomentValue_positive_attained hε hk).1
  refine highInformation_liminf_lower_of_gain_upper mode Q μ hε hγ hγ₁ hM hQ hC hn hT hr ?_
  intro c hc
  rw [gaussianMomentValue_eq_capacity hε.le] at hc
  exact (gaussianMomentCapacity_upper_gain_eventually_along hε hk n hn T hTpos hT Q μ
    (fun j => (hQ j).1) hC hLeak c hc).mono fun _ h => h.le

theorem sharpHigh_mask_attains {n T : ℕ → ℕ} {ε γ B : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hB : 1 ≤ B) {k : ℕ} (hk : 0 < k)
    (hTpos : ∀ j, 0 < T j) (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop)
    (hr : Tendsto (aspectRatio n T) atTop (𝓝 0)) (mode : DecoderMode) :
    ∃ q : ∀ j, MaskLaw (T j),
      (∀ j, mode.admissible (q j).channel ε γ B) ∧
      StaticOrderTarget k n (fun j => D (q j).channel (n j)) ∧
      FeedbackOrderTarget k n (fun j => Dfb (q j) (n j)) ∧
      Tendsto (fun j => ((n j : ℝ)/T j)*mode.risk (n j) (q j).channel) atTop
        (𝓝 (1/(4*(gaussianMomentValue ε k)^2))) := by
  obtain ⟨q,m,hm,hcal,hQ,hD,hF⟩ := gaussianCapacity_mask_sequence hε hγ₁ hB hk hTpos hn hT
  refine ⟨q,hQ mode,hD,hF,?_⟩
  exact highInformation_risk_limit_of_lower_bound mode q m (gaussianMomentValue_positive_attained hε hk).1
    hm hn hT hcal (sharpHigh_all_allowed_lower hε hγ hγ₁ hk hTpos hn hT hr mode
      (fun j => (q j).channel) (hQ mode) hD)

end Paper
