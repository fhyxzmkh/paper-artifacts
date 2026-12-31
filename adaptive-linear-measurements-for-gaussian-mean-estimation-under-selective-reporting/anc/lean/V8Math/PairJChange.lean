import V8Math.EvenTilt

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem evenTilt_meas (a : ℝ) : Measurable (evenTilt a) :=
  ((shiftLikelihood_meas a).const_mul _).add ((shiftLikelihood_meas (-a)).const_mul _)

theorem oddTilt_meas (a : ℝ) : Measurable (oddTilt a) :=
  ((shiftLikelihood_meas a).const_mul _).sub ((shiftLikelihood_meas (-a)).const_mul _)

theorem pairJ_shift_identity (a : ℝ) :
    (∫ x, pairJ (x+a) ∂standardG) - 4/3 =
      ∫ x, (evenTilt a x-1)*centeredPairJ x ∂standardG := by
  have hi : Integrable (fun x => evenTilt a x * pairJ x) standardG :=
    (evenTilt_lp a).integrable_mul pairJ_lp
  have hv : Integrable (fun x => evenTilt a x - 1) standardG :=
    ((evenTilt_lp a).integrable (by norm_num)).sub (integrable_const _)
  have hj := pairJ_lp.integrable (by norm_num)
  have h1 : Integrable (fun x => evenTilt a x*pairJ x - pairJ x) standardG := hi.sub hj
  have he (x : ℝ) : (evenTilt a x-1)*centeredPairJ x =
      (evenTilt a x*pairJ x - pairJ x)-(4/3)*(evenTilt a x-1) := by
    rw [centeredPairJ];ring
  rw [shift_mean_components a pairJ_meas pairJ_lp,
    gaussian_odd_cross (oddTilt_meas a) pairJ_meas (oddTilt_odd _) pairJ_even,add_zero]
  simp_rw [he]
  rw [integral_sub h1 (hv.const_mul _),integral_sub hi hj,integral_const_mul,
    integral_sub ((evenTilt_lp a).integrable (by norm_num)) (integrable_const _),
    integral_const,probReal_univ,one_smul,evenTilt_mean,pairJ_mean]
  ring

theorem pairJ_change (a : ℝ) :
    |(∫ x, pairJ (x+a) ∂standardG) - 4/3| ≤
      √(Real.cosh (a^2)-1) * √(16*(1/5+1/2+1/3-25/36)) := by
  have he : MemLp (fun x => evenTilt a x-1) 2 standardG :=
    (evenTilt_lp a).sub (memLp_const _)
  rw [pairJ_shift_identity]
  have h := gaussian_cauchy he centeredPairJ_lp
  rw [gNorm,gNorm,evenTilt_centered,pairJ_variance] at h
  exact h

theorem small_cosh {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 0.0002) :
    √(Real.cosh d-1) ≤ 0.708*d := by
  have h := (tilt_factor_bound hd (by linarith)).1
  have h1 : Real.exp d-1 ≤ 1.001*d := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < 1-d)
    nlinarith
  have h2 : 1-Real.exp (-d) ≤ d := by linarith [Real.add_one_le_exp (-d)]
  have h3 := mul_le_mul h1 h2 (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd)))
    (by positivity)
  have h4 : Real.exp d * Real.exp (-d) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  rw [Real.sqrt_le_iff,Real.cosh_eq]
  exact ⟨by positivity,by linarith only [h3,h4,sq_nonneg d]⟩

theorem pairOffset_bound (t : ℝ) : pairOffset t ^ 2 ≤ 1.274*t^2 := by
  rw [pairOffset_sq,show 4*t^2/π = (4/π)*t^2 by ring]
  exact mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ pi_pos];linarith only [Real.pi_gt_d20])
    (sq_nonneg t)

theorem pairJ_change_bound {t : ℝ} (ht : 0 < t) (he : t ≤ 0.01) :
    |(∫ x, pairJ (x+pairOffset t) ∂standardG) - 4/3| ≤ 2.11*t^2 := by
  have h1 := pairOffset_bound t
  have h2 := small_cosh (sq_nonneg (pairOffset t)) (by nlinarith)
  have h3 : √(16*(1/5+1/2+1/3-25/36)) ≤ 2.33 := Real.sqrt_le_iff.mpr (by norm_num)
  refine (pairJ_change _).trans ((mul_le_mul h2 h3 (Real.sqrt_nonneg _) (by positivity)).trans ?_)
  linarith only [h1,sq_nonneg t]

end
end V8.RealModel
