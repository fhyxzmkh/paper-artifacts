import Paper.DirectInversion
import Paper.Targets

set_option autoImplicit false

open Filter
open scoped Topology

namespace Paper

/-- Direct inversion gives the sharp upper constant for masks with an
asymptotically fixed normalized gain. The bound holds for both decoder classes. -/
theorem scaledRisk_upper_of_uniformMask {n T : ℕ → ℕ} (q : ∀ j, MaskLaw (T j))
    (m : ℕ → ℝ) {M : ℝ} (hM : 0 < M) (hm : Tendsto m atTop (𝓝 M))
    (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop)
    (hcal : ∀ j, Calibrated (q j).channel (fun _ => m j / Real.sqrt (T j)))
    (mode : DecoderMode) :
    ∀ c : ℝ, 1 / (4 * M^2) < c → ∀ᶠ j in atTop,
      ((n j : ℝ)/(T j : ℝ)) * mode.risk (n j) (q j).channel ≤ c := by
  have hN := hn.eventually (eventually_gt_atTop (0 : ℕ))
  have hP := hT.eventually (eventually_gt_atTop (0 : ℕ))
  have hmP := hm.eventually (lt_mem_nhds hM)
  have hConst : Tendsto (fun j => 1 / (4*(m j)^2)) atTop (𝓝 (1/(4*M^2))) := by
    exact tendsto_const_nhds.div ((hm.pow 2).const_mul 4) (by positivity)
  intro c hc
  have hlim := hConst.eventually (gt_mem_nhds hc)
  filter_upwards [hN,hP,hmP,hlim] with j hj hz hmj hjc
  let _ : Nonempty (Fin (T j)) := ⟨⟨0,hz⟩⟩
  let μ := m j / Real.sqrt (T j)
  have hTR : 0 < (T j : ℝ) := by exact_mod_cast hz
  have hnR : 0 < (n j : ℝ) := by exact_mod_cast hj
  have hμ : 0 < μ := div_pos hmj (Real.sqrt_pos.2 hTR)
  let d : JointDecoder (n j) (T j) := coordinateAsJoint (fun _ => ScalarRisk.invertGain (n j) μ)
  have hh : worstLoss (q j).channel d = (1-μ^2)/(4*(n j : ℝ)*μ^2) :=
    invertGain_worstLoss_uniform _ hj hμ.ne' (hcal j)
  have hQ : mode.risk (n j) (q j).channel ≤ worstLoss (q j).channel d := by
    cases mode
    · exact ciInf_le (worstLoss_range_bddBelow _ id) d
    · exact ciInf_le (worstLoss_range_bddBelow _ coordinateAsJoint) (fun _ =>
        ScalarRisk.invertGain (n j) μ)
  refine (mul_le_mul_of_nonneg_left hQ (by positivity)).trans ?_
  rw [hh]
  refine le_trans ?_ hjc.le
  have hden : 0 < 4 * (n j : ℝ) * μ^2 := by positivity
  have hm₀ : m j ≠ 0 := hmj.ne'
  calc
    _ ≤ ((n j : ℝ)/(T j : ℝ)) * (1/(4*(n j : ℝ)*μ^2)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg μ]) hden.le)
        (by positivity)
    _ = _ := by
      unfold μ
      rw [div_pow, Real.sq_sqrt hTR.le]
      field_simp

end Paper
