import V8Math.PairCross

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem signStep_positive_scale {a : ℝ} (ha : 0 < a) (x : ℝ) :
    signStep (a*x) = signStep x := by
  have he : a*x < 0 ↔ x < 0 :=
    by simpa using (show a*x < a*0 ↔ x < 0 from mul_lt_mul_iff_right₀ ha)
  simp [signStep,mul_pos_iff_of_pos_left ha,he]

theorem oddGaussianTail_shift (a : ℝ) :
    (∫ x, oddGaussianTail (x+a) ∂standardG) = oddGaussianTail (halfNoise*a) := by
  let F := fun z => signStep (halfNoise*a+z)
  let g := planeMix halfNoise halfNoise
  have hp := planeMix_preserving halfNoise_rotation
  have mf : Measurable F := signStep_meas.comp (measurable_const.add measurable_id)
  have hi : Integrable (F ∘ g) (standardG.prod standardG) :=
    Integrable.of_bound (mf.comp hp.measurable).aestronglyMeasurable 1
      (ae_of_all _ fun r => by rw [Real.norm_eq_abs]; exact signStep_bound _)
  have h := integral_map hp.aemeasurable (μ := standardG.prod standardG)
    (f := F) mf.aestronglyMeasurable
  rw [hp.map_eq] at h
  have he (x y : ℝ) : (F ∘ g) (x,y) = signStep (x+a+y) := by
    dsimp only [Function.comp_apply,F,g,planeMix]
    rw [show halfNoise*a+(halfNoise*x+halfNoise*y)=halfNoise*(x+a+y) by ring,
      signStep_positive_scale halfNoise_pos]
  have h1 := integral_prod _ hi
  rw [← normal_sign_mean (halfNoise*a),h]
  refine Eq.trans ?_ h1.symm
  simp_rw [he,normal_sign_mean]

theorem oddGaussianTail_shift_lower {a : ℝ} (ha : 0 ≤ a) :
    (a-a^3/12)/√π ≤ ∫ x, oddGaussianTail (x+a) ∂standardG := by
  rw [oddGaussianTail_shift,div_eq_mul_one_div,← halfUnit_eq]
  refine le_trans (le_of_eq ?_) (oddGaussianTail_bounds (mul_nonneg halfNoise_pos.le ha)).1
  unfold halfUnit
  linear_combination capBiasUnit*halfNoise*a^3/6*halfNoise_square

theorem pairOffset_pos {t : ℝ} (ht : 0 < t) : 0 < pairOffset t := by
  rw [pairOffset_eq]
  exact mul_pos (by positivity) (mul_pos ht biasUnit_pos)

theorem pair_linear_term {t : ℝ} (ht : 0 < t) :
    -(4*t)*(∫ x, oddGaussianTail (x+pairOffset t) ∂standardG) ≤
      -8/π*t^2 + 8/(3*π^2)*t^4 := by
  have hi := mul_le_mul_of_nonpos_left (oddGaussianTail_shift_lower (pairOffset_pos ht).le)
    (show -(4*t) ≤ 0 by linarith)
  refine hi.trans_eq ?_
  rw [div_eq_mul_one_div _ (√π),← halfUnit_eq,pairOffset]
  have e : halfUnit^4 = 1/π^2 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,halfUnit_sq]
    ring
  linear_combination (-8*t^2)*halfUnit_sq + (8/3*t^4)*e

end
end V8.RealModel
