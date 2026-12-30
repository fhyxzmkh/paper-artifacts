import Paper.SharpBoundedFiniteUpper
import Paper.NormalMinimaxBounded
import Paper.NormalShiftStability
import Paper.ExactBridge

set_option autoImplicit false

namespace Paper

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

theorem boundedInformation_eventually_upper_of_uniformMask
    {n T : ℕ → ℕ} (q : ∀ j, MaskLaw (T j)) (m : ℕ → ℝ) {M ratio ε : ℝ}
    (hratio : 0 < ratio) (hP : ∀ j, PureLDP (q j).channel ε)
    (hm : Tendsto m atTop (𝓝 M)) (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop)
    (hRatio : Tendsto (aspectRatio n T) atTop (𝓝 ratio))
    (hCal : ∀ j, Calibrated (q j).channel (fun _ => m j / Real.sqrt (T j)))
    (mode : DecoderMode) :
    ∀ c > normalMinimax (M/Real.sqrt ratio)/4, ∀ᶠ j in atTop, mode.risk (n j) (q j).channel ≤ c := by
  intro c hc
  let b := M/Real.sqrt ratio
  let g (j : ℕ) := m j/Real.sqrt (T j)
  let b' (j : ℕ) := Real.sqrt (n j : ℝ)*g j
  let η := (4*c-normalMinimax b)/8
  have hη : 0 < η := div_pos (by linarith [hc]) (by norm_num)
  obtain ⟨f,hf,hRange,hLoss⟩ := exists_boundedRule_normalMinimax_risk_le_add b η hη
  have hnT := (hn.eventually (eventually_gt_atTop 0)).and (hT.eventually (eventually_gt_atTop 0))
  have hb : Tendsto b' atTop (𝓝 b) := by
    have h := hm.div ((Real.continuous_sqrt.tendsto ratio).comp hRatio) (by positivity)
    refine h.congr' ?_
    filter_upwards [hnT] with j hj
    have hs : 0 < (T j : ℝ) := by exact_mod_cast hj.2
    have hn₀ : 0 < (n j : ℝ) := by exact_mod_cast hj.1
    change m j/Real.sqrt (aspectRatio n T j) = Real.sqrt (n j : ℝ)*(m j/Real.sqrt (T j : ℝ))
    rw [aspectRatio,Real.sqrt_div hs.le]
    field_simp
  have hg : Tendsto g atTop (𝓝 0) := by
    have hi := tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hT))
    simpa only [Function.comp_apply,g,div_eq_mul_inv,mul_zero] using hm.mul hi
  have hClose : Tendsto (fun j => 4*Real.sqrt (Real.exp ((b' j-b)^2)-1)) atTop (𝓝 0) := by
    have ht := (hb.sub (tendsto_const_nhds (x := b))).pow 2
    simp only [sub_self,zero_pow (by norm_num : (2:ℕ) ≠ 0)] at ht
    have hE := ((Real.continuous_exp.tendsto 0).comp ht).sub (tendsto_const_nhds (x := (1:ℝ)))
    change Tendsto (fun j => Real.exp ((b' j-b)^2)-1) atTop (𝓝 (Real.exp 0-1)) at hE
    simp only [Real.exp_zero,sub_self] at hE
    have hS := ((Real.continuous_sqrt.tendsto 0).comp hE).const_mul 4
    simpa only [Function.comp_apply,Real.sqrt_zero,mul_zero] using hS
  have hag : Tendsto (fun j => |g j|) atTop (𝓝 0) := by simpa only [abs_zero] using hg.abs
  have hUni := signCountNormalL1_uniform (fun j => |g j|) hn hag
    (fun j => abs_nonneg (g j)) hη
  filter_upwards [hnT,hUni,hClose.eventually (gt_mem_nhds hη)] with j hj hL hjc
  let t : Fin (T j) := ⟨0,hj.2⟩
  have hgIcc : g j ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(hCal j t).1.le, (calibrated_gain_lt_one_of_pureLDP (hCal j) (hP j) t).le⟩
  have hτ (r : Fin (n j+1)) :
      signCountNormalL1 (n j) (fun i => g j*sign (ScalarRisk.representative r i)) ≤ η := by
    apply (hL _ (fun i => ?_)).le
    rw [abs_mul]
    cases ScalarRisk.representative r i <;> simp [sign]
  have hW (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
      ∫ z, (f z-θ)^2 ∂gaussianReal (Real.sqrt (n j : ℝ)*g j*θ) 1 ≤ normalMinimax b+2*η := by
    have hI := abs_integral_unitGaussian_mean_sub_le (b*θ) (b' j*θ)
      (by norm_num : (0 : ℝ) ≤ 4) ((hf.sub_const _).pow_const 2)
      (fun z => ⟨sq_nonneg _,(le_abs_self _).trans (signedSquare_loss_bound (hRange z) hθ)⟩)
    have hθ₁ : θ^2 ≤ 1 := by
      have h := (sq_le_sq₀ (abs_nonneg θ) (show (0 : ℝ) ≤ 1 by norm_num)).mpr (abs_le.mpr hθ)
      simpa [sq_abs] using h
    have hSq : (b' j*θ-b*θ)^2 ≤ (b' j-b)^2 := by
      rw [← sub_mul,mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) hθ₁
    have hE := mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (sub_le_sub_right (Real.exp_le_exp.mpr hSq) 1))
      (show (0 : ℝ) ≤ 4 by norm_num)
    have hBase := hLoss ⟨θ,hθ⟩
    have hI₂ := (abs_le.mp hI).2
    change ∫ z, (f z-θ)^2 ∂gaussianReal (b*θ) 1 ≤ normalMinimax b+η at hBase
    change ∫ z, (f z-θ)^2 ∂gaussianReal (b' j*θ) 1 ≤ normalMinimax b+2*η
    linarith only [hI₂,hE,hjc,hBase]
  have hFin := boundedInformation_finite_upper (q j).channel hj.1 hj.2 hgIcc (hCal j)
    hτ f hf hRange hW mode
  apply hFin.trans
  unfold η
  linarith only [hc]

end Paper
