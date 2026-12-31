import V8Math.ShapeDelta
import V8Math.TailParts
import V8Math.SignalScalar

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel
noncomputable section

theorem signed_phi_four : phi 4 < 0.000134 := by
  have hu : capBiasUnit < 0.798 := by
    unfold capBiasUnit
    rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 0.798)]
    apply Real.sqrt_lt_sqrt (by positivity)
    rw [div_lt_iff₀ Real.pi_pos]
    linarith only [Real.pi_gt_d20]
  have he : (2.718:ℝ) < Real.exp 1 := by
    linarith only [Real.exp_one_gt_d9]
  have h8 : (2.718:ℝ)^8 < (Real.exp 1)^8 :=
    pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  rw [← Real.exp_natCast_mul] at h8
  norm_num at h8
  have hφ := tailSlope_eq (4:ℝ)
  unfold tailSlope at hφ
  norm_num at hφ
  rw [Real.exp_neg] at hφ
  have hex : 0 < Real.exp 8 := Real.exp_pos _
  have hmul : 2*phi 4 * Real.exp 8 = capBiasUnit := by
    rw [hφ]
    field_simp
  apply lt_of_not_ge
  intro h
  have hl := mul_le_mul_of_nonneg_right (show (2:ℝ)*0.000134 ≤ 2*phi 4 by linarith) hex.le
  linarith only [h8,hu,hmul,hl]

theorem signed_delta_second_cutoff {h : ℝ → ℝ} (hh : BandShape h) :
    (∫ x, x^2*|h x-signStep x| ∂standardG) ≤
      4*capBiasUnit*(1-shapeBias h)+0.000134 := by
  let g : ℝ → ℝ := (Ioi (4:ℝ)).indicator (fun x => x*(x-4))
  have hi := hh.delta_weight.mul_integrable hh.delta_meas standardG_memLp.integrable_sq
  have hj := hh.delta_weight.mul_integrable hh.delta_meas std_fourLp.integrable.abs
  have hsq := standardG_memLp.integrable_sq
  have hlin := standardG_memLp.integrable (by norm_num)
  have hg : Integrable g standardG := by
    unfold g
    refine (hsq.sub (hlin.const_mul 4)).congr ?_ |>.indicator measurableSet_Ioi
    exact ae_of_all _ fun x => by dsimp; ring
  have hgn : Integrable (fun x => g (-x)) standardG :=
    standardG_neg_preserve.integrable_comp_of_integrable hg
  have hgg : (∫ x, g x ∂standardG) = Q 4 := by
    unfold g
    rw [integral_indicator measurableSet_Ioi]
    simp_rw [show ∀ x : ℝ, x*(x-4) = x^2 - 4*x by intro x; ring]
    rw [integral_sub hsq.integrableOn (hlin.const_mul 4).integrableOn,
      integral_const_mul,standard_upper_second,standard_upper_first]
    ring
  have hgn' : (∫ x, g (-x) ∂standardG) = Q 4 :=
    (standardG_neg_preserve.integral_comp' g).trans hgg
  have hm (x : ℝ) : x^2*|h x-signStep x| ≤
      4*(|x| * |h x-signStep x|)+2*g x+2*g (-x) := by
    have hbd : |h x-signStep x| ≤ 2 := (abs_sub _ _).trans
      (by linarith [hh.bound x, signStep_bound x])
    have hb : 0 ≤ |h x-signStep x| := abs_nonneg _
    by_cases hp : 4 < x
    · have hn : ¬ 4 < -x := by linarith
      simp only [g,indicator_of_mem (show x ∈ Ioi (4:ℝ) from hp),
        indicator_of_notMem (show -x ∉ Ioi (4:ℝ) from hn),
        abs_of_pos (show 0 < x by linarith),mul_zero,add_zero]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hbd) (mul_nonneg (by linarith : 0 ≤ x) (by linarith : 0 ≤ x-4))]
    by_cases hn : 4 < -x
    · simp only [g,indicator_of_mem (show -x ∈ Ioi (4:ℝ) from hn),
        indicator_of_notMem (show x ∉ Ioi (4:ℝ) from hp),
        abs_of_neg (show x < 0 by linarith),mul_zero,add_zero]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hbd) (mul_nonneg (by linarith : 0 ≤ -x) (by linarith : 0 ≤ -x-4))]
    have hx : |x| ≤ 4 := abs_le.mpr ⟨by linarith,le_of_not_gt hp⟩
    simp only [g,indicator_of_notMem (show x ∉ Ioi (4:ℝ) from hp),
      indicator_of_notMem (show -x ∉ Ioi (4:ℝ) from hn),mul_zero ,add_zero]
    rw [← sq_abs x]
    nlinarith only [mul_nonneg (mul_nonneg (abs_nonneg x) (sub_nonneg.mpr hx)) hb]
  calc
    _ ≤ ∫ x, (4*(|x| * |h x-signStep x|)+2*g x+2*g (-x)) ∂standardG :=
      integral_mono hi (((hj.const_mul 4).add (hg.const_mul 2)).add (hgn.const_mul 2)) hm
    _ = 4*capBiasUnit*(1-shapeBias h)+4*Q 4 := by
      have hl : Integrable (fun x : ℝ => 4*(|x| * |h x-signStep x|)+2*g x) standardG :=
        (hj.const_mul 4).add (hg.const_mul 2)
      rw [integral_add hl (hgn.const_mul 2),
        integral_add (hj.const_mul 4) (hg.const_mul 2),
        integral_const_mul,integral_const_mul,integral_const_mul,hh.delta_first,hgg,hgn']
      ring
    _ ≤ _ := by linarith only [mills 4,signed_phi_four]

end
end V8.RealModel
