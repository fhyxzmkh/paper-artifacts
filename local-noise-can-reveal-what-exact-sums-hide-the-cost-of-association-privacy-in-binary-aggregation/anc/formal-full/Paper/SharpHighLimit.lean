import Paper.SharpHighRegular
import Paper.SharpHighCoordinate
import Paper.SharpHighUpper

set_option autoImplicit false

namespace Paper

open Filter
open scoped Topology

theorem highInformation_liminf_lower_of_gain_upper
    {n T : ℕ → ℕ} (mode : DecoderMode) (Q : ∀ j, Channel (T j))
    (μ : ∀ j, Fin (T j) → ℝ) {ε γ B M : ℝ} (hε : 0 < ε) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hM : 0 < M) (hQ : ∀ j, mode.admissible (Q j) ε γ B) (hC : ∀ j, Calibrated (Q j) (μ j))
    (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop)
    (hr : Tendsto (aspectRatio n T) atTop (𝓝 0))
    (hGain : ∀ c : ℝ, M < c → ∀ᶠ j in atTop, (∑ t, μ j t)/Real.sqrt (T j) ≤ c) :
    ((1 / (4*M^2) : ℝ) : EReal) ≤
      liminf (fun j => ((((n j : ℝ)/T j)*mode.risk (n j) (Q j) : ℝ) : EReal)) atTop := by
  cases mode
  · exact scaledJointRisk_liminf_lower_of_gain_upper Q μ hε hγ hγ₁ hM
      (fun j => (hQ j).1) hC (fun j => (hQ j).2.2) hn hT hr hGain
  · exact scaledCoordinateRisk_liminf_lower_of_gain_upper Q μ hM
      (fun j => (hQ j).1) hC hn hT hr hGain

theorem highInformation_risk_limit_of_lower_bound {n T : ℕ → ℕ}
    (mode : DecoderMode) (q : ∀ j, MaskLaw (T j)) (m : ℕ → ℝ) {M : ℝ} (hM : 0 < M)
    (hm : Tendsto m atTop (𝓝 M)) (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop)
    (hcal : ∀ j, Calibrated (q j).channel (fun _ => m j / Real.sqrt (T j)))
    (hlower : ((1 / (4*M^2) : ℝ) : EReal) ≤
      liminf (fun j => ((((n j : ℝ)/T j)*mode.risk (n j) (q j).channel : ℝ) : EReal)) atTop) :
    Tendsto (fun j => ((n j : ℝ)/T j)*mode.risk (n j) (q j).channel) atTop (𝓝 (1/(4*M^2))) := by
  apply tendsto_order.2
  constructor
  · intro c hc
    obtain ⟨w,hcw,hw⟩ := exists_between hc
    have hW : (w : EReal) < ((1/(4*M^2) : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr hw
    have h := ((le_liminf_iff).1 hlower) (w : EReal) hW
    filter_upwards [h] with j hj
    exact hcw.trans_le (EReal.coe_lt_coe_iff.mp hj).le
  · intro c hc
    obtain ⟨w,hw,hwc⟩ := exists_between hc
    filter_upwards [scaledRisk_upper_of_uniformMask q m hM hm hn hT hcal mode w hw] with j hj
    exact hj.trans_lt hwc

end Paper
