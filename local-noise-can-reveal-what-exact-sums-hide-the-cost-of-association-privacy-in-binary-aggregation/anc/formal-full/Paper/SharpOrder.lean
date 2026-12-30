import Paper.SharpHighTarget
import Paper.SharpBoundedAttainment
import Paper.SharpParityTarget
import Paper.Saturation

set_option autoImplicit false

namespace Paper

open Filter
open scoped Topology

private theorem sharpSaturation_liminf_lower {n T : ℕ → ℕ} {ε γ B : ℝ}
    (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop)
    (hRatio : Tendsto (aspectRatio n T) atTop atTop)
    (mode : DecoderMode) (Q : ∀ j, Channel (T j)) (hQ : ∀ j, mode.admissible (Q j) ε γ B) :
    ((1/4 : ℝ) : EReal) ≤ liminf (fun j => (mode.risk (n j) (Q j) : EReal)) atTop := by
  have hLimit := saturation_risk_limit Q (fun j => (hQ j).1) hn hT hRatio mode
  refine (le_liminf_iff).2 fun w hw => ?_
  obtain ⟨r,hwr,hr⟩ := exists_between hw
  have hcoe : (r.toReal : EReal) = r :=
    EReal.coe_toReal (ne_of_lt (hr.trans_le le_top)) (ne_of_gt (bot_le.trans_lt hwr))
  have hr' : r.toReal < 1/4 := by
    rw [← hcoe] at hr
    exact EReal.coe_lt_coe_iff.1 hr
  filter_upwards [hLimit.eventually (lt_mem_nhds hr')] with j hj
  rw [← hcoe] at hwr
  exact hwr.trans (EReal.coe_lt_coe_iff.2 hj)

/-- The sharp fixed-order bounds for both decoder classes and all three aspect ratios. -/
theorem sharpOrder_rate (ε γ B : ℝ) : SharpOrderTarget ε γ B := by
  intro hε hγ hγ₁ hB
  refine ⟨fun k hk => (gaussianMomentValue_positive_attained hε (by omega : 0 < k)).2,
    fun _ hk => gaussianMomentValue_adjacent_orders hε hk,?_⟩
  intro k hk n T hpos hn hT s hs mode
  have hk₀ : 0 < k := by omega
  have hTpos (j : ℕ) : 0 < T j := (hpos j).2
  cases s with
  | highInformation =>
    refine ⟨?_, sharpHigh_mask_attains hε hγ hγ₁ hB hk₀ hTpos hn hT hs mode⟩
    intro Q hQ hD
    exact sharpHigh_all_allowed_lower hε hγ hγ₁ hk₀ hTpos hn hT hs mode Q hQ hD
  | boundedInformation ratio hratio =>
    refine ⟨?_, sharpBounded_mask_attains hε hγ hγ₁ hB hratio hk₀ hTpos hn hT hs mode⟩
    intro Q hQ hD
    exact sharpBounded_all_allowed_lower hε hγ hγ₁ hratio hk₀ hTpos hn hT hs mode Q hQ hD
  | saturation =>
    refine ⟨?_, sharpSaturation_mask_attains k hk hε hγ₁ hB hTpos hn hT hs mode⟩
    intro Q hQ _
    exact sharpSaturation_liminf_lower hn hT hs mode Q hQ

end Paper
