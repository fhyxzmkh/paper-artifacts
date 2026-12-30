import Slack
import Paper.SharpOrder
import Boundary
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Paper Sprint Filter Topology
namespace Comparison
variable {T n : ℕ → ℕ} {Q : ∀ j, Channel (T j)} {s : ℕ → ℝ}
    {ε γ M : ℝ} {k : ℕ}

/-- The sole experiment construction obligation, at the two relevant scales. -/
def localModels (n : ℕ → ℕ) (Q : ∀ j, Channel (T j)) (ε γ M : ℝ) : ScaleRegime → Prop
  | .highInformation => ∀ H : ℝ, 0 < H →
      attainable n Q (fun j => (n j:ℝ)/T j) ε γ (H^2) (H*M)
  | .boundedInformation a _ => attainable n Q (fun _ => 1) ε γ 1 (M/Real.sqrt a)
  | .saturation => True

theorem high_limit (S : Setting n Q s ε γ) (hm : 0 < M)
    (ha : ∀ H : ℝ, 0 < H → attainable n Q s ε γ (H^2) (H*M)) :
    ((1/(4*M^2):ℝ):EReal) ≤ limitingRisk n Q s := by
  by_contra! h
  obtain ⟨w,hw,h'⟩ := exists_between h
  have hcoe := EReal.coe_toReal (ne_of_lt (h'.trans_le le_top))
    (ne_of_gt (bot_le.trans_lt hw))
  have hlt : w.toReal < 1/(4*M^2) := EReal.coe_lt_coe_iff.mp (hcoe.symm ▸ h')
  have ht : Tendsto (fun u : ℝ => (M^2+Real.pi^2*u^2)⁻¹ / 4) (𝓝[>] 0)
      (𝓝 (1/(4*M^2))) := by
    have hc : ContinuousAt (fun u : ℝ => (M^2+Real.pi^2*u^2)⁻¹ / 4) 0 := by
      fun_prop (disch:=positivity)
    have he : (M^2+Real.pi^2*(0:ℝ)^2)⁻¹ / 4 = 1/(4*M^2) := by ring
    rw [← he]
    exact hc.continuousWithinAt
  obtain ⟨u,hu,hu'⟩ := ((show ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u from self_mem_nhdsWithin).and
    (ht.eventually (lt_mem_nhds hlt))).exists
  have hL := via_information S (sq_pos_of_pos (inv_pos.mpr hu))
    (by positivity) (ha u⁻¹ (by positivity))
  have he : (u⁻¹)^2 * ((u⁻¹*M)^2+Real.pi^2)⁻¹ / 4 =
      (M^2+Real.pi^2*u^2)⁻¹ / 4 := by field_simp
  rw [he] at hL
  have hgt := EReal.coe_lt_coe_iff.mpr hu'
  rw [hcoe] at hgt
  exact (hw.trans hgt).not_ge hL

/-- The limits in the original metric, conditional on constructing localModels.
The saturated case uses no approximation or face assumption. -/
theorem sharp_lower (hε : 0 < ε) (hγ : 0 < γ) (hγ' : γ ≤ 1) (hk : 1 ≤ k)
    (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop)
    (reg : ScaleRegime) (hr : reg.valid n T)
    (hp : ∀ j, PureLDP (Q j) ε)
    (hf : reg ≠ .saturation → ∀ᶠ j in atTop, Faces (Q j) γ)
    (hc : localModels n Q ε γ (gaussianMomentValue ε k) reg) :
    (reg.value (gaussianMomentValue ε k) : EReal) ≤
    liminf (fun j => (reg.metric (n j) (T j) (jointRisk (n j) (Q j)) : EReal)) atTop := by
  have hM := (gaussianMomentValue_positive_attained hε (show 0 < k by omega)).1
  have hu : (Real.exp ε)⁻¹/2*γ ≤ 1 := by
    have hi := inv_le_one_of_one_le₀ (Real.one_le_exp_iff.mpr hε.le)
    exact (mul_le_mul (by linarith : (Real.exp ε)⁻¹/2 ≤ 1) hγ' hγ.le zero_le_one).trans_eq
      (one_mul _)
  cases reg with
  | highInformation =>
    have he : Tendsto (fun j => (n j:ℝ)/T j/(n j:ℝ)) atTop (𝓝 0) := by
      have g : Tendsto (fun j => 1/(T j:ℝ)) atTop (𝓝 0) :=
        (tendsto_natCast_atTop_atTop.comp hT).const_div_atTop _
      apply g.congr'
      filter_upwards [hn.eventually (eventually_gt_atTop 0)] with j hj
      have hj' : 0 < (n j:ℝ) := by exact_mod_cast hj
      field_simp
    exact high_limit (s:=fun j => (n j:ℝ)/T j)
      ⟨hn,Eventually.of_forall hp,hf (by simp),hγ,hu,Eventually.of_forall (fun j => by positivity),he⟩ hM hc
  | boundedInformation a h =>
    have S : Setting n Q (fun _ => 1) ε γ :=
      ⟨hn,Eventually.of_forall hp,hf (by simp),hγ,hu,Eventually.of_forall (fun _ => zero_le_one),
        (tendsto_natCast_atTop_atTop.comp hn).const_div_atTop _⟩
    have hl := via_gaussian S zero_lt_one
      (show 0 ≤ gaussianMomentValue ε k / Real.sqrt a by positivity) hc
    simpa only [one_mul,limitingRisk,ScaleRegime.value,ScaleRegime.metric] using hl
  | saturation =>
    apply real_eventual_liminf (x:=fun j => jointRisk (n j) (Q j))
    have hl := saturation_risk_limit Q hp hn hT hr DecoderMode.joint
    intro c hc'
    exact (hl.eventually (lt_mem_nhds hc')).mono fun _ h => h.le

/-- An unconditional matching upper bound within the smaller class with fourth moment ≤ 3T². -/
theorem mask_upper (hε : 0 < ε) (hk : 1 ≤ k)
    (hpos : ∀ j, 0 < n j ∧ 0 < T j)
    (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop)
    (reg : ScaleRegime) (hr : reg.valid n T) :
    ∃ q : ∀ j, MaskLaw (T j),
      (∀ j, PureLDP (q j).channel ε ∧ (∃ μ, Calibrated (q j).channel μ) ∧
        Faces (q j).channel 1 ∧ fourth (q j).channel ≤ 3*(T j:ℝ)^2) ∧
      StaticOrderTarget k n (fun j => D (q j).channel (n j)) ∧
      FeedbackOrderTarget k n (fun j => Dfb (q j) (n j)) ∧
      Tendsto (fun j => reg.metric (n j) (T j) (jointRisk (n j) (q j).channel))
        atTop (𝓝 (reg.value (gaussianMomentValue ε k))) := by
  have H := (sharpOrder_rate ε 1 1 hε zero_lt_one le_rfl le_rfl).2.2
    k hk n T hpos hn hT reg hr DecoderMode.joint
  obtain ⟨q,hq,hs,hf,hl⟩ := H.2
  refine ⟨q,?_,hs,hf,hl⟩
  intro j
  have h : Regular (q j).channel 1 1 := (hq j).2.2
  obtain ⟨a,b⟩ := old_implies_faces_and_fourth zero_le_one h
  exact ⟨(hq j).1,(hq j).2.1,a,by simpa using b⟩

#print axioms sharp_lower
#print axioms mask_upper
end Comparison
