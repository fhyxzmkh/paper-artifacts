import Paper.Decision
import Paper.ExactBudget

set_option autoImplicit false

namespace Paper

variable {n T : ℕ}

theorem MaskLaw.channel_regular (q : MaskLaw T) {γ B : ℝ} (hγ : γ ≤ 1) (hB : 1 ≤ B) :
    Regular q.channel γ B := by
  constructor
  · intro y
    rw [q.uniformOutputDensity_channel]
    exact hγ
  · simp [densityL2, q.uniformOutputDensity_channel, hB]

theorem equalGainMask_admissible (n : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hT : 0 < T) (hδ : 0 ≤ δ) :
    (equalGainMask hε hT).channel ∈ admissibleChannels n T ε δ := by
  obtain ⟨hp, hd⟩ := equalGainMask_exact_private (n := n) hε hT
  exact ⟨hp, ⟨_, equalGainMask_calibrated hε hT⟩, hd.symm ▸ hδ⟩

theorem admissibleChannels_nonempty (n : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hT : 0 < T) (hδ : 0 ≤ δ) :
    (admissibleChannels n T ε δ).Nonempty :=
  ⟨_, equalGainMask_admissible n hε hT hδ⟩

theorem admissibleRegularChannels_nonempty (n : ℕ) {ε δ γ B : ℝ}
    (hε : 0 < ε) (hT : 0 < T) (hδ : 0 ≤ δ) (hγ : γ ≤ 1) (hB : 1 ≤ B) :
    (admissibleRegularChannels n T ε δ γ B).Nonempty :=
  ⟨_, equalGainMask_admissible n hε hT hδ, (equalGainMask hε hT).channel_regular hγ hB⟩
 
theorem oneColumn_twoUsers_exact (ε : ℝ) (hε : 0 < ε) :
    D (equalGainMask hε (T := 1) (by decide)).channel 2 = 0 :=
  (equalGainMask_exact_private (n := 2) hε (T := 1) (by decide)).2

end Paper