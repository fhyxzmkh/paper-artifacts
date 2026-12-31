import V8Math.TailBridge

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

theorem factor_deriv (j : ℕ) (x a : ℝ) :
    HasDerivAt (fun u => b.factor j u x) (b.factor (j+1) a x) a := by
  convert (((hasDerivAt_id' a).mul_const (b.excess x)).exp.const_mul (b.excess x^j)) using 1
  · rfl
  unfold factor
  rw [pow_succ]
  ring

theorem D_deriv (j : ℕ) (a : ℝ) : HasDerivAt (b.D j) (b.D (j+1) a) a := by
  have hm (n : ℕ) (y : ℝ) := (b.factor_int n y).integrableOn (s := Ioi b.t)
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := b.factor j) (F' := b.factor (j+1))
    (Iio_mem_nhds (show a < a+1 by linarith))
    (Eventually.of_forall fun y => (hm j y).aestronglyMeasurable)
    (hm j a) (hm (j+1) a).aestronglyMeasurable
    (bound := b.factor (j+1) (a+1)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx u hu
      rw [Real.norm_eq_abs,abs_of_nonneg (b.factor_nonneg _ _ hx)]
      exact b.factor_mono _ hx (le_of_lt hu)) (hm _ _)
    (ae_of_all _ fun x u _ => b.factor_deriv j x u)
  exact hd.2.const_mul b.c

theorem D_zero (a : ℝ) : b.D 0 a =
    b.c * (exp (-(a*b.h)*b.t+(a*b.h)^2/2)*Q (b.t-a*b.h)) := by
  let g := (Ioi b.t).indicator (fun _ => (1:ℝ))
  have mg : Measurable g := measurable_const.indicator measurableSet_Ioi
  have hh := shiftLikelihood_integral (a*b.h) mg
  have ee (x : ℝ) : shiftLikelihood (a*b.h) x*g x =
      (Ioi b.t).indicator (shiftLikelihood (a*b.h)) x := by
    by_cases hx : x ∈ Ioi b.t <;> simp [g,hx]
  have e (x : ℝ) : g (x+a*b.h) = (Ioi (b.t-a*b.h)).indicator (fun _ => (1:ℝ)) x := by
    simp [g,indicator,sub_lt_iff_lt_add]
  simp_rw [ee,e] at hh
  rw [integral_indicator measurableSet_Ioi,integral_indicator measurableSet_Ioi,setIntegral_const,
    smul_eq_mul,mul_one,real_tail,sub_zero] at hh
  unfold D factor
  simp_rw [pow_zero,one_mul,b.tilt_factor]
  rw [integral_const_mul,hh]

theorem D_origin : b.D 0 0 = b.c*Q b.t := by simp [b.D_zero]

end TailBridge

end
end V8.RealModel
