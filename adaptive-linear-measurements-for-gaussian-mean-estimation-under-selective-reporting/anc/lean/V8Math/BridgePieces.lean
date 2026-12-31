import V8Math.BridgeContinuous

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

def coreLine (a u y : ℝ) := 1+(b.d a-b.k a*y)*(1-u*y/b.t)

def coreSlope (a u x : ℝ) := -u*b.d a/b.t - b.k a*(1-2*u*x/b.t)

def piece (a x : ℝ) : ℝ → ℝ :=
  if x < -b.t then fun y => exp (-a*b.excess (-y))
  else if x < 0 then b.coreLine a (-1)
  else if x < b.t then b.coreLine a 1
  else fun y => exp (a*b.excess y)

def slope (a x : ℝ) :=
  if x < -b.t then a*b.h*b.weight a x
  else if x < 0 then b.coreSlope a (-1) x
  else if x < b.t then b.coreSlope a 1 x
  else a*b.h*b.weight a x

theorem slope_meas (a : ℝ) : Measurable (b.slope a) := by
  have := (b.weight_moments a).meas
  unfold slope coreSlope
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) ?_
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) ?_
      (Measurable.ite (measurableSet_lt measurable_id measurable_const) ?_ ?_)) <;> fun_prop

theorem core_deriv (a u x : ℝ) :
    HasDerivAt (b.coreLine a u) (b.coreSlope a u x) x := by
  have e := hasDerivAt_id' x
  convert (((e.const_mul (b.k a)).const_sub (b.d a)).mul
    (((e.const_mul u).div_const b.t).const_sub 1)).const_add 1 using 1
  · rfl
  simp only [coreSlope]
  ring

theorem piece_eq (a x : ℝ) : b.weight a x = b.piece a x x := by
  unfold piece
  split_ifs with h₁ h₂ h₃
  · exact b.weight_left _ h₁.le
  · have hx : |x| ≤ b.t := by rw [abs_le]; constructor <;> linarith [b.tp]
    rw [b.weight_inside a hx,b.tent_inside hx,coreLine,abs_of_neg h₂,neg_one_mul]
  · have hx : |x| ≤ b.t := by rw [abs_le]; constructor <;> linarith
    rw [b.weight_inside a hx,b.tent_inside hx,coreLine,abs_of_nonneg (le_of_not_gt h₂),one_mul]
  · exact b.weight_right _ (le_of_not_gt h₃)

theorem piece_deriv (a x : ℝ) : HasDerivAt (b.piece a x) (b.slope a x) x := by
  unfold piece slope
  split_ifs with h₁ h₂ h₃
  · rw [b.weight_left _ h₁.le]
    convert ((((hasDerivAt_id' x).neg.sub_const b.t).const_mul b.h).const_mul (-a)).exp
      using 1
    · rfl
    simp only [excess,Pi.neg_apply]
    ring
  · exact b.core_deriv _ _ _
  · exact b.core_deriv _ _ _
  · rw [b.weight_right _ (le_of_not_gt h₃)]
    convert ((((hasDerivAt_id' x).sub_const b.t).const_mul b.h).const_mul a).exp using 1
    · rfl
    simp only [excess]
    ring

end TailBridge

end
end V8.RealModel
