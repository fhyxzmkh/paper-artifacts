import Paper.SharpBoundedLimitLower
import Paper.SharpHighCoordinate
import Paper.GaussianMomentTarget
import Paper.GaussianGainUpper
import Paper.HardCoordinateLemma

set_option autoImplicit false

namespace Paper

open Filter
open scoped Topology

theorem boundedInformation_hardCoordinate_select
    {n T : ℕ → ℕ} (mode : DecoderMode) (Q : ∀ j, Channel (T j))
    (μ : ∀ j, Fin (T j) → ℝ) {ε γ B M : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hP : ∀ j, mode.admissible (Q j) ε γ B)
    (hC : ∀ j, Calibrated (Q j) (μ j)) (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop)
    (hGain : ∀ c : ℝ, M < c → ∀ᶠ j in atTop, (∑ t, μ j t)/Real.sqrt (T j) ≤ c) :
    ∀ K : ℝ, M < K → ∀ e : ℝ, 0 < e → ∀ᶠ j in atTop,
      ∃ t : Fin (T j), Real.sqrt (T j)*μ j t ≤ K ∧
        (match mode with
        | .joint => ∀ θ ∈ Set.Icc (-1 : ℝ) 1, TV (tiltedRelease (Q j) (n j) t θ)
            (idealHardCoordinateMass (Q j) t (θ*μ j t)) ≤ e
        | .coordinate => True) := by
  intro K hK e he
  cases mode with
  | joint =>
    obtain ⟨C,E,_,_,N,_,h⟩ := hardCoordinateLemma (B := B) hε hγ hγ₁
    obtain ⟨c,hc,hcK⟩ := exists_between hK
    have hN : Tendsto (fun j => Real.sqrt (n j : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
    have hT' : Tendsto (fun j => Real.sqrt (T j : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hT)
    have hT'' := Real.tendsto_sqrt_atTop.comp hT'
    have hE : Tendsto (fun j => C * ((Real.sqrt (Real.sqrt (T j : ℝ)))⁻¹ + (Real.sqrt (n j : ℝ))⁻¹))
        atTop (𝓝 0) := by
      simpa only [Function.comp_apply,add_zero,mul_zero] using
        ((tendsto_inv_atTop_zero.comp hT'').add (tendsto_inv_atTop_zero.comp hN)).const_mul C
    filter_upwards [hn.eventually (eventually_ge_atTop 2),hT.eventually (eventually_ge_atTop N),
      hGain c hc,(hT'.const_div_atTop E).eventually (gt_mem_nhds (sub_pos.mpr hcK)),
      hE.eventually (gt_mem_nhds he)] with j hnj htj hG hErr hE'
    obtain ⟨⟨t,ht,hG'⟩,hTV⟩ := h (n j) (T j) hnj htj (Q j) (μ j) (hP j).1 (hC j) (hP j).2.2
    refine ⟨t, by linarith only [hG,hG',hErr], ?_⟩
    intro θ hθ
    have hLaw : tiltedRelease (Q j) (n j) t θ = fun k : Counts (n j) (T j) =>
        ∑ x : Matrix (n j) (T j), (∏ i, tiltedInputMass t θ (x i))*releaseMass (Q j) x k :=
      funext (tilted_aggregate_law (Q j) (n j) t θ)
    rw [hLaw]
    exact ((hTV t ht θ hθ).trans hE'.le)
  | coordinate =>
    filter_upwards [hT.eventually (eventually_gt_atTop 0),hGain K hK] with j hj hG
    obtain ⟨t,ht⟩ := exists_coordinate_normalized_gain_le_mean hj (μ j)
    exact ⟨t,ht.trans hG,trivial⟩

theorem sharpBounded_all_allowed_lower {n T : ℕ → ℕ} {ε γ B ratio : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hratio : 0 < ratio) {k : ℕ} (hk : 0 < k)
    (hTpos : ∀ j, 0 < T j) (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop)
    (hRatio : Tendsto (aspectRatio n T) atTop (𝓝 ratio))
    (mode : DecoderMode) (Q : ∀ j, Channel (T j))
    (hQ : ∀ j, mode.admissible (Q j) ε γ B)
    (hD : StaticOrderTarget k n (fun j => D (Q j) (n j))) :
    ((normalMinimax (gaussianMomentValue ε k / Real.sqrt ratio)/4 : ℝ) : EReal) ≤
      liminf (fun j => (mode.risk (n j) (Q j) : EReal)) atTop := by
  choose μ hC using fun j => (hQ j).2.1
  have hLeak (hk₂ : 2 ≤ k) : Asymptotics.IsLittleO atTop
      (fun j => D (Q j) (n j)) (fun j => (n j : ℝ)^(1-(k : ℝ)/2)) := by
    rcases hD with h | h
    · omega
    · exact h.2
  let M := gaussianMomentValue ε k
  have hM : 0 < M := (gaussianMomentValue_positive_attained hε hk).1
  have hGain (c : ℝ) (hc : M < c) : ∀ᶠ j in atTop, (∑ t, μ j t)/Real.sqrt (T j) ≤ c := by
    have hcap : gaussianMomentCapacity k (Real.exp ε) < c :=
      by rw [← gaussianMomentValue_eq_capacity hε.le k]; exact hc
    exact (gaussianMomentCapacity_upper_gain_eventually_along hε hk n hn T hTpos hT Q μ
      (fun j => (hQ j).1) hC hLeak c hcap).mono fun _ h => h.le
  have hμ₁ (j : ℕ) (t : Fin (T j)) : μ j t ≤ 1 :=
    (calibrated_gain_lt_one_of_pureLDP (hC j) (hQ j).1 t).le
  have hGood := boundedInformation_hardCoordinate_select mode Q μ hε hγ hγ₁ hQ hC hn hT hGain
  have hLower (c : ℝ) (hc : c < normalMinimax (M/Real.sqrt ratio)/4) :
      ∀ᶠ j in atTop, c ≤ mode.risk (n j) (Q j) := by
    cases mode with
    | joint =>
      exact boundedInformation_eventually_lower_of_hardCoordinates .joint Q μ hM hratio hn hT
        hRatio hC hμ₁ hGood c hc
    | coordinate =>
      exact boundedInformation_eventually_lower_of_hardCoordinates .coordinate Q μ hM hratio hn hT
        hRatio hC hμ₁ hGood c hc
  refine (le_liminf_iff).2 fun w hw => ?_
  obtain ⟨r,hwr,hr⟩ := exists_between hw
  have hcoe : ((r.toReal : ℝ) : EReal) = r :=
    EReal.coe_toReal (ne_of_lt (hr.trans_le le_top)) (ne_of_gt (bot_le.trans_lt hwr))
  have hc : r.toReal < normalMinimax (M/Real.sqrt ratio)/4 := by
    rw [← hcoe] at hr
    exact EReal.coe_lt_coe_iff.1 hr
  filter_upwards [hLower _ hc] with j hj
  apply hwr.trans_le
  rw [← hcoe]
  exact EReal.coe_le_coe_iff.2 hj

end Paper
