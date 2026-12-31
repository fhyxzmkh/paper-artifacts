import V8Math.BridgeMoments
import V8Math.BridgeSlope

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

theorem tent_odd : (∫ x, x*b.tent x ∂standardG) = 0 :=
  integral_odd_standardG (measurable_id.mul b.tent_cont.measurable)
    (fun x => by rw [b.tent_neg,neg_mul])

theorem tent_x_int : Integrable (fun x => x*b.tent x) standardG := by
  apply (b.tent_int 1).mono (measurable_id.mul b.tent_cont.measurable).aestronglyMeasurable
  filter_upwards with x
  simp [Real.norm_eq_abs]

theorem tent_moments : b.Moments b.tent (b.B 0) 0 := by
  refine ⟨b.tent_cont.measurable,?_,b.tent_x_int,?_,by rw [b.tent_odd,mul_zero]⟩
  · simpa using b.tent_int 0
  · simp [B]

theorem tent_x_moments : b.Moments (fun x => x*b.tent x) 0 (b.B 2) := by
  refine ⟨measurable_id.mul b.tent_cont.measurable,b.tent_x_int,?_,
    by rw [b.tent_odd,mul_zero],?_⟩
  · have h := b.tent_int 2
    simp_rw [sq_abs,sq,mul_assoc] at h
    exact h
  · simp_rw [B,sq_abs,sq,mul_assoc]

def adjust (p q x : ℝ) := (p-q*x)*b.tent x

theorem adjust_moments (p q : ℝ) :
    b.Moments (b.adjust p q) (p*b.B 0) (-q*b.B 2) := by
  have e : b.adjust p q = fun x => p*b.tent x+(-q)*(x*b.tent x) := by
    funext x
    unfold adjust
    ring
  rw [e]
  simpa using (b.tent_moments.scale p).add (b.tent_x_moments.scale (-q))

def tailShift (a x : ℝ) := b.slice 0 a x + (-1)*b.slice 0 0 x

theorem shift_moments (a : ℝ) :
    b.Moments (b.tailShift a) (b.D 0 a-b.c*Q b.t) (a*b.h*b.D 0 a) := by
  apply ((b.slice_main a).add ((b.slice_main 0).scale (-1))).change_bound
  · rw [b.D_origin]
    ring
  · ring

end TailBridge

end
end V8.RealModel
