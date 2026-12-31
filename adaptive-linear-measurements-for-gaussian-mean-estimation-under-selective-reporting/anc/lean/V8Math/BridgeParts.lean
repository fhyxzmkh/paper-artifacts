import V8Math.TailBridge

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

theorem factor_step (j : ℕ) (a x : ℝ) :
    b.factor (j+1) a x = b.h*(x-b.t)*b.factor j a x := by
  unfold factor excess
  rw [pow_succ]
  ring

theorem factor_space (j : ℕ) (a x : ℝ) :
    HasDerivAt (fun y => b.h*b.factor j a y)
      (x*(b.h*b.factor j a x)+
        ((j:ℝ)*b.h^2*b.factor (j-1) a x-b.h*(b.t-a*b.h)*b.factor j a x-
          b.factor (j+1) a x)) x := by
  have he : HasDerivAt b.excess b.h x := by
    simpa only [mul_one] using! ((hasDerivAt_id' x).sub_const b.t).const_mul b.h
  convert (((he.pow j).mul (he.const_mul a).exp).const_mul b.h) using 1
  · rfl
  rw [b.factor_step]
  simp only [factor,Pi.pow_apply]
  ring

theorem factor_recurrence (j : ℕ) (a : ℝ) :
    b.D (j+1) a = (j:ℝ)*b.h^2*b.D (j-1) a - b.h*(b.t-a*b.h)*b.D j a +
      b.c*(b.h*b.factor j a b.t*phi b.t) := by
  have i1 := (b.factor_int (j-1) a).const_mul ((j:ℝ)*b.h^2)
  have i2 := (b.factor_int j a).const_mul (b.h*(b.t-a*b.h))
  have i3 := b.factor_int (j+1) a
  have H := gaussian_upper_parts ((b.factor_int j a).const_mul b.h)
    ((i1.sub i2).sub i3) (b.factor_space j a) b.t
  simp only [Pi.sub_apply] at H
  have i12 : Integrable (fun x => (j:ℝ)*b.h^2*b.factor (j-1) a x-
      b.h*(b.t-a*b.h)*b.factor j a x) standardG := i1.sub i2
  rw [integral_sub i12.integrableOn i3.integrableOn] at H
  rw [integral_sub i1.integrableOn i2.integrableOn,integral_const_mul,integral_const_mul] at H
  unfold D
  linear_combination -b.c*H

theorem D_first (a : ℝ) :
    b.D 1 a = b.h*(b.c*phi b.t-(b.t-a*b.h)*b.D 0 a) := by
  rw [b.factor_recurrence 0]
  simp [factor,excess]
  ring

theorem D_next (j : ℕ) (a : ℝ) :
    b.D (j+2) a = ((j:ℝ)+1)*b.h^2*b.D j a - b.h*(b.t-a*b.h)*b.D (j+1) a := by
  rw [b.factor_recurrence (j+1)]
  simp [factor,excess]

end TailBridge

end
end V8.RealModel
