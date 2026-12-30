import Proxy
import Signal
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Paper Sprint Filter Topology
namespace Comparison
variable {n T : ℕ → ℕ} {Q : ∀ j, Channel (T j)} {s r : ℕ → ℝ} {ε γ A B : ℝ}

/-- A comparison of aggregate experiments with one positive endpoint to check.
No normal approximation for general row scores is assumed. -/
theorem reduction
    (D : ∀ j, Model (Q j) (r j)) (hn : Tendsto n atTop atTop)
    (hp : ∀ᶠ j in atTop, PureLDP (Q j) ε)
    (hf : ∀ᶠ j in atTop, Faces (Q j) γ)
    (hg : 0 < γ) (hu : (Real.exp ε)⁻¹/2*γ ≤ 1)
    (hs : ∀ᶠ j in atTop, 0 ≤ s j)
    (hr : Tendsto (fun j => s j * r j^2) atTop (𝓝 A))
    (hsmall : Tendsto (fun j => s j / (n j:ℝ)) atTop (𝓝 0))
    (hb : 0 ≤ B)
    (h2 : Tendsto (fun j => (n j:ℝ)*(D j).g.moment 2) atTop (𝓝 (B^2)))
    (h4 : Tendsto (fun j => (n j:ℝ)*(D j).g.moment 4) atTop (𝓝 0))
    (he : Tendsto (fun j => (D j).delta (n j) ((Real.exp ε)⁻¹/2*γ)) atTop (𝓝 0)) :
    let risk := liminf (fun j => ((s j * jointRisk (n j) (Q j):ℝ):EReal)) atTop
    ((A * normalMinimax B / 4 : ℝ) : EReal) ≤ risk ∧
    ((A * (B^2+Real.pi^2)⁻¹ / 4 : ℝ) : EReal) ≤ risk := by
  let g := fun j => (D j).g
  obtain ⟨hm,hb'⟩ := signal_limits g hn h2 h4 hb
  have hfin := hn.eventually (eventually_gt_atTop 0)
  have hpos : ∀ᶠ j in atTop, 0 ≤ signal g n j :=
    hfin.mono fun j hj => (finite_signal g j hj).1.le
  have hw : ∀ᶠ j in atTop, Nonempty (Witness (Q j) (n j) (signal g n j) (r j)
      ((D j).delta (n j) ((Real.exp ε)⁻¹/2*γ))) := by
    filter_upwards [hfin,hp,hf,hm.eventually (gt_mem_nhds zero_lt_one)] with j hj hq hface hjm
    obtain ⟨hm0,hE⟩ := finite_signal g j hj
    exact (D j).witness hj hq hface hg hu hm0 hjm.le hE
  exact ⟨scaled_liminf hn hw hs hr hsmall he (gaussian_limit hn hm hb'),
    scaled_liminf hn hw hs hr hsmall he (information_limit hm hpos hb')⟩

#print axioms reduction
end Comparison
