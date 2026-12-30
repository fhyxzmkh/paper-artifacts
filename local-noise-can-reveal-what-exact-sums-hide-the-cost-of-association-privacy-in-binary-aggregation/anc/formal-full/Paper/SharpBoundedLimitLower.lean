import Paper.SharpBoundedFinite
import Paper.NormalMinimaxContinuity
import Paper.NormalMinimaxMonotonicity
import Paper.Targets

set_option autoImplicit false

namespace Paper
open Filter
open scoped Topology

private theorem tendsto_reciprocal_nat_succ :
    Tendsto (fun j : ℕ => ((j : ℝ)+1)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop.2 fun r =>
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop r)).mono
      fun _ hj => by linarith)

theorem boundedInformation_eventually_lower_of_hardCoordinates
    {n T : ℕ → ℕ} (mode : DecoderMode) (Q : ∀ j, Channel (T j))
    (μ : ∀ j, Fin (T j) → ℝ) {M ratio : ℝ} (hM : 0 < M) (hratio : 0 < ratio)
    (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop)
    (hRatio : Tendsto (aspectRatio n T) atTop (𝓝 ratio))
    (hCal : ∀ j, Calibrated (Q j) (μ j)) (hμ : ∀ j t, μ j t ≤ 1)
    (hGood : ∀ K : ℝ, M < K → ∀ e : ℝ, 0 < e → ∀ᶠ j in atTop,
      ∃ t : Fin (T j), Real.sqrt (T j)*μ j t ≤ K ∧
        (match mode with
        | .joint => ∀ θ ∈ Set.Icc (-1 : ℝ) 1, TV (tiltedRelease (Q j) (n j) t θ)
            (idealHardCoordinateMass (Q j) t (θ*μ j t)) ≤ e
        | .coordinate => True)) :
    ∀ c : ℝ, c < normalMinimax (M/Real.sqrt ratio)/4 →
      ∀ᶠ j in atTop, c ≤ mode.risk (n j) (Q j) := by
  intro c hc
  let b := M/Real.sqrt ratio
  have hb : 0 < b := div_pos hM (Real.sqrt_pos.2 hratio)
  have h0 : 4*c < normalMinimax b := by linarith [hc]
  let h (j : ℕ) := ((j : ℝ)+1)⁻¹
  have hh : Tendsto h atTop (𝓝 0) := tendsto_reciprocal_nat_succ
  have hSignal : Tendsto (fun j => b+h j) atTop (𝓝 b) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := b)).add hh
  have hR := ((normalMinimax_continuous.tendsto b).comp hSignal).eventually (lt_mem_nhds h0)
  obtain ⟨i,hi⟩ := hR.exists
  let B := b + h i
  have hB : b < B := lt_add_of_pos_right _ (by unfold h; positivity)
  have hR₁ : 4*c < normalMinimax B := hi
  have hRC : Tendsto (fun j => (4*c)*(1+h j)) atTop (𝓝 (4*c)) := by
    simpa only [add_zero,mul_one] using ((tendsto_const_nhds (x := (1:ℝ))).add hh).const_mul (4*c)
  obtain ⟨i',hi'⟩ := (hRC.eventually (gt_mem_nhds hR₁)).exists
  let ρ := h i'
  have hρ : 0 < ρ := by unfold ρ h; positivity
  have hcut : 4*(1+ρ)*c < normalMinimax B := by nlinarith only [show (4*c)*(1+ρ) < normalMinimax B from hi']
  let τ := (normalMinimax B-4*(1+ρ)*c)/20
  have hτ : 0 < τ := div_pos (sub_pos.mpr hcut) (by norm_num)
  have hBs : M < B*Real.sqrt ratio := (div_lt_iff₀ (Real.sqrt_pos.2 hratio)).mp hB
  obtain ⟨K,hMK,hKB⟩ := exists_between hBs
  have hK : 0 < K := hM.trans hMK
  have hBound : K/Real.sqrt ratio < B := (div_lt_iff₀ (Real.sqrt_pos.2 hratio)).mpr hKB
  have hRatio' : Tendsto (fun j => K/Real.sqrt (aspectRatio n T j)) atTop (𝓝 (K/Real.sqrt ratio)) := by
    exact tendsto_const_nhds.div ((Real.continuous_sqrt.tendsto ratio).comp hRatio) (by positivity)
  have hInvT : Tendsto (fun j => K/Real.sqrt (T j : ℝ)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hT)).const_div_atTop K
  have hUniform := signCountNormalL1_uniform (fun j => K/Real.sqrt (T j : ℝ)) hn hInvT
    (fun j => div_nonneg hK.le (Real.sqrt_nonneg _)) hτ
  have hPenalty : Tendsto (fun j => (1+ρ⁻¹)/(n j : ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hn).const_div_atTop _
  filter_upwards [hn.eventually (eventually_gt_atTop 0),hT.eventually (eventually_gt_atTop 0),
    hGood K hMK τ hτ,hUniform,hRatio'.eventually (gt_mem_nhds hBound),
    hPenalty.eventually (gt_mem_nhds hτ)] with j hnj hTj hSel hLL hq hpen
  obtain ⟨t,hGain,hTV⟩ := hSel
  have hTR : 0 < (T j : ℝ) := by exact_mod_cast hTj
  have hnR : 0 < (n j : ℝ) := by exact_mod_cast hnj
  have hm₀ := (hCal j t).1.le
  have hm₁ := hμ j t
  have hmK : μ j t ≤ K/Real.sqrt (T j : ℝ) :=
    (le_div_iff₀ (Real.sqrt_pos.2 hTR)).2 (by simpa only [mul_comm (μ j t)] using hGain)
  have hJL (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
      signCountNormalL1 (n j) (fun _ => μ j t*θ) ≤ τ := by
    apply (hLL _ (fun i => ?_)).le
    rw [abs_mul,abs_of_nonneg hm₀]
    exact ((mul_le_mul_of_nonneg_left (abs_le.mpr hθ) hm₀).trans_eq (mul_one _)).trans hmK
  have he : Real.sqrt (n j : ℝ)*μ j t =
      (Real.sqrt (T j : ℝ)*μ j t) / Real.sqrt (aspectRatio n T j) := by
    rw [aspectRatio,Real.sqrt_div hTR.le]
    field_simp
  have hq' : Real.sqrt (n j : ℝ)*μ j t ≤ B := by
    rw [he]
    exact (div_le_div_of_nonneg_right hGain (Real.sqrt_nonneg _)).trans hq.le
  have hN : normalMinimax B ≤ normalMinimax (Real.sqrt (n j : ℝ)*μ j t) :=
    normalMinimax_antitoneOn_nonneg (by exact mul_nonneg (Real.sqrt_nonneg _) hm₀)
      ((hb.trans hB).le) hq'
  cases mode with
  | joint =>
    refine le_trans ?_ (boundedInformation_finite_joint_lower (Q j) t hnj ⟨hm₀,hm₁⟩ hρ hTV hJL)
    apply (le_div_iff₀ (show (0 : ℝ) < 4*(1+ρ) by positivity)).2
    rw [mul_comm c]
    dsimp only [τ] at hpen ⊢
    linarith only [hpen,hN,hcut]
  | coordinate =>
    refine le_trans ?_ (boundedInformation_finite_coordinate_lower (Q j) t hnj (hCal j) hρ hJL)
    apply (le_div_iff₀ (show (0 : ℝ) < 4*(1+ρ) by positivity)).2
    rw [mul_comm c]
    dsimp only [τ] at hpen ⊢
    linarith only [hpen,hN,hcut]

end Paper
