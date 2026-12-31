import V8Math.PairJ

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def evenTilt (a x : ℝ) := (1/2)*shiftLikelihood a x + (1/2)*shiftLikelihood (-a) x
def oddTilt (a x : ℝ) := (1/2)*shiftLikelihood a x - (1/2)*shiftLikelihood (-a) x

theorem evenTilt_lp (a : ℝ) : MemLp (evenTilt a) 2 standardG :=
  ((shiftLikelihood_lp a).const_mul (1/2:ℝ)).add ((shiftLikelihood_lp (-a)).const_mul _)

theorem oddTilt_lp (a : ℝ) : MemLp (oddTilt a) 2 standardG :=
  ((shiftLikelihood_lp a).const_mul (1/2:ℝ)).sub ((shiftLikelihood_lp (-a)).const_mul _)

theorem evenTilt_mean (a : ℝ) : (∫ x, evenTilt a x ∂standardG) = 1 := by
  have h (t : ℝ) : Integrable (shiftLikelihood t) standardG ∧
      (∫ x, shiftLikelihood t x ∂standardG) = 1 := standardG_tilt t
  unfold evenTilt
  rw [integral_add ((h a).1.const_mul _) ((h (-a)).1.const_mul _),
    integral_const_mul,integral_const_mul,(h a).2,(h (-a)).2]
  norm_num

theorem shiftLikelihood_kernel (a b : ℝ) :
    (∫ x, shiftLikelihood a x * shiftLikelihood b x ∂standardG) = Real.exp (a*b) := by
  have he (x : ℝ) : shiftLikelihood a x * shiftLikelihood b x =
      Real.exp (a*b) * shiftLikelihood (a+b) x := by
    unfold shiftLikelihood
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [integral_const_mul,show (∫ x, shiftLikelihood (a+b) x ∂standardG) = 1
    from (standardG_tilt _).2,mul_one]

theorem evenTilt_second (a : ℝ) : (∫ x, evenTilt a x ^ 2 ∂standardG) = Real.cosh (a^2) := by
  unfold evenTilt
  rw [gaussian_square_mix (shiftLikelihood_lp a) (shiftLikelihood_lp (-a))]
  simp only [sq,shiftLikelihood_kernel]
  rw [neg_mul_neg,mul_neg,Real.cosh_eq]
  ring

theorem evenTilt_centered (a : ℝ) :
    (∫ x, (evenTilt a x-1)^2 ∂standardG) = Real.cosh (a^2)-1 := by
  have he (x : ℝ) : evenTilt a x - 1 = 1*evenTilt a x+(-1)*1 := by ring
  simp_rw [he]
  rw [gaussian_square_mix (evenTilt_lp a) (memLp_const 1),evenTilt_second]
  simp only [one_pow,integral_const,probReal_univ,one_smul,mul_one,evenTilt_mean]
  ring

theorem shiftLikelihood_reflect (a x : ℝ) : shiftLikelihood a (-x) = shiftLikelihood (-a) x := by
  simp [shiftLikelihood]

theorem gaussian_odd_cross {f g : ℝ → ℝ} (mf : Measurable f) (mg : Measurable g)
    (hf : ∀ x, f (-x) = -f x) (hg : ∀ x, g (-x) = g x) :
    (∫ x, f x*g x ∂standardG) = 0 :=
  integral_odd_standardG (mf.mul mg) (fun x => by rw [hf,hg,neg_mul])

theorem evenTilt_even (a x : ℝ) : evenTilt a (-x) = evenTilt a x := by
  simp only [evenTilt,shiftLikelihood_reflect,neg_neg,add_comm]

theorem oddTilt_odd (a x : ℝ) : oddTilt a (-x) = -oddTilt a x := by
  simp only [oddTilt,shiftLikelihood_reflect,neg_neg]
  ring

theorem shift_even_odd (a x : ℝ) : shiftLikelihood a x = evenTilt a x + oddTilt a x := by
  unfold evenTilt oddTilt
  ring

theorem shift_mean_components (a : ℝ) {f : ℝ → ℝ} (mf : Measurable f)
    (hf : MemLp f 2 standardG) :
    (∫ x, f (x+a) ∂standardG) =
      (∫ x, evenTilt a x*f x ∂standardG) + ∫ x, oddTilt a x*f x ∂standardG := by
  have h1 : Integrable (fun x => evenTilt a x*f x) standardG := (evenTilt_lp a).integrable_mul hf
  have h2 : Integrable (fun x => oddTilt a x*f x) standardG := (oddTilt_lp a).integrable_mul hf
  rw [← shiftLikelihood_integral a mf,← integral_add h1 h2]
  simp_rw [shift_even_odd,add_mul]

theorem gaussian_cauchy {f g : ℝ → ℝ} (hf : MemLp f 2 standardG) (hg : MemLp g 2 standardG) :
    |∫ x, f x*g x ∂standardG| ≤ gNorm f*gNorm g := by
  have he : (∫ x, f x*g x ∂standardG) = inner ℝ (hg.toLp g) (hf.toLp f) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
    simp only [RCLike.inner_apply,conj_trivial,hx,hy]
  rw [he,gNorm_toLp hf,gNorm_toLp hg,mul_comm]
  exact abs_real_inner_le_norm _ _

end
end V8.RealModel
