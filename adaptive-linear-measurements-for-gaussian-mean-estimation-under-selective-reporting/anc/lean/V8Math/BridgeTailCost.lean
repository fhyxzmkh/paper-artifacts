import V8Math.BridgeTailRate

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

theorem right_moment (a : ℝ) (j : ℕ) :
    IntegrableOn (fun x => b.excess x^j*b.pdf a x) (Ioi b.t) ∧
    (∫ x in Ioi b.t, b.excess x^j*b.pdf a x) = b.D j a := by
  have h : EqOn (fun x => b.excess x^j*b.pdf a x)
      (fun x => b.c*(b.factor j a x*phi x)) (Ioi b.t) := by
    intro x hx
    dsimp only
    rw [pdf,rel,b.weight_right _ (mem_Ioi.mp hx).le,factor]
    ring
  rw [b.std_moment]
  exact ⟨(b.factor_density_int j a).integrableOn.congr_fun h.symm measurableSet_Ioi,
    setIntegral_congr_fun measurableSet_Ioi h⟩

def tailCost (a : ℝ) :=
  (2/(b.t-b.h)^2)*b.D 2 a + (2*(b.h/(b.t-b.h)^2)^2)*b.D 0 a

def tailMajor (a x : ℝ) := (2/(b.t-b.h)^2)*(b.excess x^2*b.pdf a x) +
  (2*(b.h/(b.t-b.h)^2)^2)*(b.excess x^0*b.pdf a x)

theorem tail_major_stats (a : ℝ) :
    IntegrableOn (b.tailMajor a) (Ioi b.t) ∧
    (∫ x in Ioi b.t, b.tailMajor a x) = b.tailCost a := by
  have i1 := (b.right_moment a 2).1.const_mul (2/(b.t-b.h)^2)
  have i2 := (b.right_moment a 0).1.const_mul (2*(b.h/(b.t-b.h)^2)^2)
  refine ⟨i1.add i2,?_⟩
  unfold tailMajor tailCost
  rw [integral_add i1 i2,integral_const_mul,integral_const_mul,
    (b.right_moment a 2).2,(b.right_moment a 0).2]

theorem tail_mono : Monotone b.tailCost := by
  intro a d h
  exact add_le_add (mul_le_mul_of_nonneg_left (b.D_mono 2 h) (by positivity))
    (mul_le_mul_of_nonneg_left (b.D_mono 0 h) (by positivity))

theorem tail_compare (ht : b.h < b.t) {a x : ℝ} (ha : a ≤ 1) (hx : b.t ≤ x) :
    b.speed a x^2*b.pdf a x ≤ b.tailMajor a x := by
  have hp := b.speed_tail_ge a hx
  have hu := pow_le_pow_left₀ hp (b.speed_tail_bound ht ha hx) 2
  have hh : b.speed a x^2 ≤ 2/(b.t-b.h)^2*b.excess x^2 + 2*(b.h/(b.t-b.h)^2)^2 := by
    have hd := sq_nonneg (b.excess x/(b.t-b.h)-b.h/(b.t-b.h)^2)
    have e : 2/(b.t-b.h)^2*b.excess x^2 = 2*(b.excess x/(b.t-b.h))^2 := by rw [div_pow];ring
    rw [e]
    linarith only [hu,hd]
  have he : 0 ≤ b.pdf a x := by
    rw [pdf,rel,b.weight_right a hx]
    exact mul_nonneg (mul_nonneg b.cp.le (exp_pos _).le) (phi_pos _).le
  apply (mul_le_mul_of_nonneg_right hh he).trans_eq
  unfold tailMajor
  ring

end TailBridge

end
end V8.RealModel
