import Transfer
import Paper.SharpBoundedLimitLower
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Paper Filter Topology
namespace Comparison

variable {n T : ℕ → ℕ} {Q : ∀ j, Channel (T j)}
    {m r e s : ℕ → ℝ} {A L B : ℝ}

def EventuallyHard (n : ℕ → ℕ) (m : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ c : ℝ, c < L → ∀ᶠ j in atTop, Hard (n j) (m j) c

theorem gaussian_limit (hn : Tendsto n atTop atTop)
    (hm : Tendsto m atTop (𝓝 0))
    (hb : Tendsto (fun j => Real.sqrt (n j) * m j) atTop (𝓝 B)) :
    EventuallyHard n m (normalMinimax B) := by
  intro c hc
  let τ := (normalMinimax B - c)/8
  have ht : 0 < τ := by unfold τ; linarith
  have hg := (normalMinimax_continuous.tendsto B).comp hb
  have ha : c + 4*τ < normalMinimax B := by unfold τ;linarith
  have hm' : Tendsto (fun j => |m j|) atTop (𝓝 0) := by simpa using hm.abs
  filter_upwards [hn.eventually (eventually_gt_atTop 0),hg.eventually (lt_mem_nhds ha),
    signCountNormalL1_uniform _ hn hm' (fun j => abs_nonneg _) ht] with j hj hL hu
  change c+4*τ < normalMinimax (Real.sqrt (n j) * m j) at hL
  have h (θ : ℝ) (hθ : θ ∈ Set.Icc (-1:ℝ) 1) :
      signCountNormalL1 (n j) (fun _ => m j * θ) ≤ τ := by
    refine (hu _ fun _ => ?_).le
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr hθ) (abs_nonneg _)).trans_eq (mul_one _)
  intro d hd U hU
  exact le_trans (by linarith only [hL] :
    c ≤ normalMinimax (Real.sqrt (n j) * m j) - 4*τ) (gaussian hj h d hd U hU)

theorem information_limit (hm : Tendsto m atTop (𝓝 0))
    (hm₀ : ∀ᶠ j in atTop, 0 ≤ m j)
    (hb : Tendsto (fun j => Real.sqrt (n j) * m j) atTop (𝓝 B)) :
    EventuallyHard n m ((B^2 + Real.pi^2)⁻¹) := by
  intro c hc
  have hsq : Tendsto (fun j => (n j:ℝ)*m j^2) atTop (𝓝 (B^2)) := by
    simpa only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] using hb.pow 2
  have den : Tendsto (fun j => 1-m j^2) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (hm.pow 2)
  have hg : Tendsto (fun j => ((n j:ℝ)*m j^2/(1-m j^2)+Real.pi^2)⁻¹)
      atTop (𝓝 ((B^2+Real.pi^2)⁻¹)) := by
    have ht : Tendsto (fun j => (n j:ℝ)*m j^2/(1-m j^2)) atTop (𝓝 (B^2)) := by
      have e := hsq.div den one_ne_zero
      rw [div_one] at e
      exact e
    exact (ht.add_const (Real.pi^2)).inv₀ (by positivity)
  filter_upwards [hm₀,hm.eventually (gt_mem_nhds zero_lt_one),
    hg.eventually (lt_mem_nhds hc)] with j hj h1 hL
  intro d hd U hU
  exact hL.le.trans (information (n j) hj h1 d hd U hU)

lemma real_eventual_liminf {x : ℕ → ℝ} {b : ℝ}
    (h : ∀ a : ℝ, a < b → ∀ᶠ j in atTop, a ≤ x j) :
    (b:EReal) ≤ liminf (fun j => (x j:EReal)) atTop := by
  refine (le_liminf_iff).2 fun w hw => ?_
  obtain ⟨u,hwu,hub⟩ := exists_between hw
  have he : (u.toReal:EReal) = u :=
    EReal.coe_toReal (ne_of_lt (hub.trans_le le_top)) (ne_of_gt (bot_le.trans_lt hwu))
  have hu : u.toReal < b := EReal.coe_lt_coe_iff.mp (he.symm ▸ hub)
  filter_upwards [h _ hu] with j hj
  apply hwu.trans_le
  rw [← he]
  exact EReal.coe_le_coe_iff.mpr hj

theorem scaled_liminf
    (hn : Tendsto n atTop atTop)
    (hw : ∀ᶠ j in atTop, Nonempty (Witness (Q j) (n j) (m j) (r j) (e j)))
    (hs : ∀ᶠ j in atTop, 0 ≤ s j)
    (hr : Tendsto (fun j => s j * r j^2) atTop (𝓝 A))
    (hsmall : Tendsto (fun j => s j / (n j:ℝ)) atTop (𝓝 0))
    (he : Tendsto e atTop (𝓝 0))
    (hL : EventuallyHard n m L) :
    (((A*L/4:ℝ)):EReal) ≤ liminf (fun j => ((s j * jointRisk (n j) (Q j):ℝ):EReal)) atTop := by
  apply real_eventual_liminf
  intro c hc
  let V (ρ : ℝ) := A*(L-ρ)/(4*(1+ρ))
  have hcont : ContinuousAt V 0 := by unfold V; fun_prop (disch:=norm_num)
  have h0 : c < V 0 := by simpa [V] using hc
  have hV : ∀ᶠ ρ in 𝓝[>] (0:ℝ), c < V ρ := (hcont.tendsto.eventually (lt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ρ,hcρ,hρ⟩ := (hV.and (show ∀ᶠ ρ in 𝓝[>] (0:ℝ), 0 < ρ from self_mem_nhdsWithin)).exists
  change 0 < ρ at hρ
  have hlim : Tendsto (fun j =>
      (s j * r j^2 * ((L-ρ)-8*e j) - (1+ρ⁻¹)*(s j/(n j:ℝ))) / (4*(1+ρ)))
      atTop (𝓝 (V ρ)) := by
    simpa only [V,mul_zero,sub_zero] using
      ((hr.mul ((tendsto_const_nhds (x:=L-ρ)).sub (he.const_mul 8))).sub
        (hsmall.const_mul (1+ρ⁻¹))).div_const (4*(1+ρ))
  filter_upwards [hw,hs,hn.eventually (eventually_gt_atTop 0),hL (L-ρ) (by linarith),
    hlim.eventually (lt_mem_nhds hcρ)] with j hj hsj hnj hl hv
  obtain ⟨w⟩ := hj
  refine hv.le.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (lower w hnj hρ hl) hsj))
  ring

#print axioms gaussian_limit
#print axioms information_limit
#print axioms scaled_liminf
end Comparison
