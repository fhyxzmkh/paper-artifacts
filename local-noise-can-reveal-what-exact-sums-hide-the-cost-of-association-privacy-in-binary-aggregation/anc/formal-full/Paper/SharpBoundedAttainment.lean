import Paper.SharpBoundedTargetLower
import Paper.SharpBoundedLimitUpper
import Paper.SharpMaskSequence

set_option autoImplicit false

namespace Paper

open Filter
open scoped Topology

theorem sharpBounded_mask_attains {n T : ℕ → ℕ} {ε γ B ratio : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hB : 1 ≤ B) (hratio : 0 < ratio)
    {k : ℕ} (hk : 0 < k) (hTpos : ∀ j, 0 < T j)
    (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop)
    (hRatio : Tendsto (aspectRatio n T) atTop (𝓝 ratio)) (mode : DecoderMode) :
    ∃ q : ∀ j, MaskLaw (T j),
      (∀ j, mode.admissible (q j).channel ε γ B) ∧
      StaticOrderTarget k n (fun j => D (q j).channel (n j)) ∧
      FeedbackOrderTarget k n (fun j => Dfb (q j) (n j)) ∧
      Tendsto (fun j => mode.risk (n j) (q j).channel) atTop
        (𝓝 (normalMinimax (gaussianMomentValue ε k/Real.sqrt ratio)/4)) := by
  obtain ⟨q,m,hm,hcal,hQ,hD,hF⟩ := gaussianCapacity_mask_sequence hε hγ₁ hB hk hTpos hn hT
  refine ⟨q,hQ mode,hD,hF,?_⟩
  have hl := sharpBounded_all_allowed_lower hε hγ hγ₁ hratio hk hTpos hn hT hRatio mode
    (fun j => (q j).channel) (hQ mode) hD
  have hu := boundedInformation_eventually_upper_of_uniformMask q m hratio (fun j => (hQ mode j).1)
    hm hn hT hRatio hcal mode
  apply tendsto_order.2
  constructor
  · intro c hc
    obtain ⟨w,hcw,hw⟩ := exists_between hc
    have hW : (w : EReal) < ((normalMinimax (gaussianMomentValue ε k/Real.sqrt ratio)/4 : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.mpr hw
    have h := ((le_liminf_iff).1 hl) (w : EReal) hW
    filter_upwards [h] with j hj
    exact hcw.trans (EReal.coe_lt_coe_iff.mp hj)
  · intro c hc
    obtain ⟨w,hw,hwc⟩ := exists_between hc
    filter_upwards [hu w hw] with j hj
    exact hj.trans_lt hwc

end Paper
