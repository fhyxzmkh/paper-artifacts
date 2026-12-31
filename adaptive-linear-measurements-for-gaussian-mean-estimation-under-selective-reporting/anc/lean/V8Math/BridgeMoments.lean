import V8Math.BridgeSlice
import V8Math.BridgeTent

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

structure Moments (f : ℝ → ℝ) (m r : ℝ) : Prop where
  meas : Measurable f
  int : Integrable f standardG
  xint : Integrable (fun x => x*f x) standardG
  mass : b.c*(∫ x, f x ∂standardG) = m
  first : b.c*(∫ x, x*f x ∂standardG) = r

namespace Moments
variable {b} {f g : ℝ → ℝ} {m n r s : ℝ}

theorem change_bound (h : b.Moments f m r) (hm : m = n) (hr : r = s) :
    b.Moments f n s := hm ▸ hr ▸ h

theorem add (h : b.Moments f m r) (k : b.Moments g n s) :
    b.Moments (fun x => f x+g x) (m+n) (r+s) := by
  refine ⟨h.meas.add k.meas,h.int.add k.int,?_,?_,?_⟩
  · simp_rw [mul_add]
    exact h.xint.add k.xint
  · rw [integral_add h.int k.int,mul_add,h.mass,k.mass]
  · simp_rw [mul_add]
    rw [integral_add h.xint k.xint,mul_add,h.first,k.first]

theorem scale (h : b.Moments f m r) (u : ℝ) :
    b.Moments (fun x => u*f x) (u*m) (u*r) := by
  have e (x : ℝ) : x*(u*f x) = u*(x*f x) := mul_left_comm _ _ _
  refine ⟨h.meas.const_mul _,h.int.const_mul _,?_,?_,?_⟩
  · simp_rw [e]
    exact h.xint.const_mul _
  · rw [integral_const_mul,mul_left_comm,h.mass]
  · simp_rw [e]
    rw [integral_const_mul,mul_left_comm,h.first]

theorem reflect (h : b.Moments f m r) : b.Moments (fun x => f (-x)) m (-r) := by
  have e (x : ℝ) : x*f (-x) = -((-x)*f (-x)) := by ring
  refine ⟨h.meas.comp measurable_neg,reflect_int h.int,?_,?_,?_⟩
  · simp_rw [e]
    exact (reflect_int h.xint).neg
  · rw [gaussian_reflection h.meas,h.mass]
  · simp_rw [e]
    have hm : Measurable (fun x => x*f x) := measurable_id.mul h.meas
    rw [integral_neg,gaussian_reflection hm,mul_neg,h.first]

end Moments

theorem slice_moments (j : ℕ) (a : ℝ) :
    b.Moments (b.slice j a) (b.D j a) (b.t*b.D j a + b.D (j+1) a / b.h) :=
  ⟨b.slice_meas _ _,b.slice_int _ _,b.slice_x_int _ _,b.slice_moment _ _,b.slice_x _ _⟩

theorem slice_main (a : ℝ) :
    b.Moments (b.slice 0 a) (b.D 0 a) (b.c*phi b.t + a*b.h*b.D 0 a) :=
  ⟨b.slice_meas _ _,b.slice_int _ _,b.slice_x_int _ _,b.slice_moment _ _,b.slice_mean _⟩

theorem one_moments : b.Moments (fun _ => 1) b.c 0 := by
  have h : (∫ x, x ∂standardG) = 0 := integral_odd_standardG measurable_id (fun _ => rfl)
  refine ⟨measurable_const,integrable_const _,?_,by simp,by simp [h]⟩
  simpa only [mul_one] using standardG_memLp.integrable (by norm_num : (1:ENNReal) ≤ 2)

end TailBridge

end
end V8.RealModel
