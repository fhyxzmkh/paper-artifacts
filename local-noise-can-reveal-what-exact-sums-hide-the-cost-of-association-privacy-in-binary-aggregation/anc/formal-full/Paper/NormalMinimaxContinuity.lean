import Paper.NormalMinimaxBounded
import Paper.NormalShiftStability

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace Paper

private noncomputable def boundedNormalShiftModulus (a b : ℝ) : ℝ :=
  4 * Real.sqrt (Real.exp ((b-a)^2) - 1)

private theorem boundedNormalShiftModulus_symm (a b : ℝ) :
    boundedNormalShiftModulus a b = boundedNormalShiftModulus b a := by
  unfold boundedNormalShiftModulus
  rw [show (b-a)^2 = (a-b)^2 by ring]

private theorem normalMinimax_le_add (a b : ℝ) :
    normalMinimax b ≤ normalMinimax a + boundedNormalShiftModulus a b := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨d,hd,hRange,hRisk⟩ := exists_boundedRule_normalMinimax_risk_le_add a η hη
  apply normalMinimax_le_of_boundedRule b _ d hd hRange
  intro θ
  let loss (z : ℝ) := (d z - θ.val)^2
  have hMeas : Measurable loss := (hd.sub_const _).pow_const _
  have hBound (z : ℝ) : 0 ≤ loss z ∧ loss z ≤ 4 :=
    ⟨sq_nonneg _,normalBoundedLoss_le_four (hRange z) θ⟩
  have hVariation := abs_integral_unitGaussian_mean_sub_le (a*θ.val) (b*θ.val)
    (by norm_num : (0 : ℝ) ≤ 4) hMeas hBound
  have hθ : θ.val^2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg θ.val)
      (abs_le.2 θ.property) 2
  have hShift : (b*θ.val-a*θ.val)^2 ≤ (b-a)^2 := by
    rw [← sub_mul, mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) hθ
  have hE : 4 * Real.sqrt (Real.exp ((b*θ.val-a*θ.val)^2)-1) ≤ boundedNormalShiftModulus a b :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_sub_right (Real.exp_monotone hShift) _)) (by norm_num)
  have hCompare : (∫ z, loss z ∂gaussianReal (b*θ.val) 1) -
      (∫ z, loss z ∂gaussianReal (a*θ.val) 1) ≤ boundedNormalShiftModulus a b :=
    (le_abs_self _).trans (hVariation.trans hE)
  have hOld : (∫ z, loss z ∂gaussianReal (a*θ.val) 1) ≤ normalMinimax a + η := hRisk θ
  change (∫ z, loss z ∂gaussianReal (b*θ.val) 1) ≤ _
  linarith only [hOld, hCompare]

theorem normalMinimax_continuous : Continuous normalMinimax := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  have hMod : Continuous (boundedNormalShiftModulus a) := by unfold boundedNormalShiftModulus; fun_prop
  have hZero : boundedNormalShiftModulus a a = 0 := by simp [boundedNormalShiftModulus]
  have hLim : Tendsto (boundedNormalShiftModulus a) (𝓝 a) (𝓝 0) := by
    have hAt : ContinuousAt (boundedNormalShiftModulus a) a := hMod.continuousAt
    change Tendsto (boundedNormalShiftModulus a) (𝓝 a) (𝓝 (boundedNormalShiftModulus a a)) at hAt
    rwa [hZero] at hAt
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [hLim.eventually (gt_mem_nhds hε)] with b hb
  rw [Real.dist_eq]
  refine (abs_le.2 ⟨?_,?_⟩).trans_lt hb
  · have h := normalMinimax_le_add b a
    rw [boundedNormalShiftModulus_symm b a] at h
    linarith only [h]
  · linarith only [normalMinimax_le_add a b]

end Paper
