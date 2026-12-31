import V8Math.ShiftGap

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def tiltTranslate (a : ℝ) (f : ℝ → ℝ) (x : ℝ) := shiftLikelihood a x * f (x-a)

theorem tiltTranslate_sq (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    tiltTranslate a f x ^ 2 = Real.exp (a^2) * (shiftLikelihood (2*a) x * f (x-a)^2) := by
  have e : shiftLikelihood a x ^ 2 = Real.exp (a^2) * shiftLikelihood (2*a) x := by
    rw [shiftLikelihood,shiftLikelihood,sq,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [tiltTranslate,mul_pow,e,mul_assoc]

theorem tiltTranslate_norm (a : ℝ) {f : ℝ → ℝ} (mf : Measurable f) :
    gNorm (tiltTranslate a f) = Real.exp (a^2/2) * gNorm (fun x => f (x+a)) := by
  have hm : Measurable (fun x => f (x-a)^2) := (mf.comp (measurable_id.sub_const a)).pow_const _
  unfold gNorm
  simp_rw [tiltTranslate_sq]
  rw [integral_const_mul,shiftLikelihood_integral _ hm]
  simp_rw [show ∀ x : ℝ, x+2*a-a = x+a by intro x;ring]
  have he : √(Real.exp (a^2)) = Real.exp (a^2/2) := by
    exact Real.sqrt_eq_rpow _ |>.trans (by rw [← Real.exp_mul, mul_one_div])
  rw [Real.sqrt_mul (Real.exp_pos _).le,he]

theorem tiltTranslate_lp (a : ℝ) {f : ℝ → ℝ} (mf : Measurable f)
    (hf : MemLp (fun x => f (x+a)) 2 standardG) : MemLp (tiltTranslate a f) 2 standardG := by
  have mm : Measurable (tiltTranslate a f) :=
    (shiftLikelihood_meas _).mul (mf.comp (measurable_id.sub_const _))
  apply (memLp_two_iff_integrable_sq mm.aestronglyMeasurable).mpr
  let g := fun x => f (x-a)^2
  have mg : Measurable g := (mf.comp (measurable_id.sub_const a)).pow_const _
  have hi : Integrable g (gaussianReal (2*a) 1) := by
    have e : standardG.map (fun x => x+2*a) = gaussianReal (2*a) 1 := by
      rw [standardG,gaussianReal_map_add_const,zero_add]
    rw [← e,integrable_map_measure mg.aestronglyMeasurable (by fun_prop)]
    simpa only [Function.comp_def,g,show ∀ x : ℝ, x+2*a-a = x+a by intro x;ring]
      using hf.integrable_sq
  rw [gaussian_shift_density,integrable_withDensity_iff (shiftLikelihood_meas _).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
  have ht (x) : (ENNReal.ofReal (shiftLikelihood (2*a) x)).toReal = shiftLikelihood (2*a) x :=
    ENNReal.toReal_ofReal (Real.exp_pos _).le
  simp_rw [ht,mul_comm (g _) _] at hi
  simp_rw [tiltTranslate_sq]
  exact hi.const_mul _

theorem tiltTranslate_deriv {f g : ℝ → ℝ} (h : ∀ y, HasDerivAt f (g y) y)
    (x a : ℝ) :
    HasDerivAt (fun t => tiltTranslate t f x)
      (tiltTranslate a (fun y => y*f y-g y) x) a := by
  have hl : HasDerivAt (fun t => shiftLikelihood t x) ((x-a)*shiftLikelihood a x) a := by
    unfold shiftLikelihood
    convert (((hasDerivAt_id' a).mul_const x).sub (((hasDerivAt_id' a).pow 2).div_const 2)).exp
      using 1
    norm_num
    ring
  have hr := (h (x-a)).comp a ((hasDerivAt_id' a).const_sub x)
  convert hl.mul hr using 1
  · rfl
  · simp only [tiltTranslate,Function.comp_apply]
    ring

end
end V8.RealModel
