import V8Math.BridgeParts
import V8Math.BridgeDeriv
import V8Math.AbsTailMoments

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

def slice (j : ℕ) (a : ℝ) := (Ioi b.t).indicator (b.factor j a)

theorem slice_meas (j : ℕ) (a : ℝ) : Measurable (b.slice j a) := by
  unfold slice factor excess
  apply Measurable.indicator _ measurableSet_Ioi
  fun_prop

theorem slice_int (j : ℕ) (a : ℝ) : Integrable (b.slice j a) standardG :=
  (b.factor_int j a).indicator measurableSet_Ioi

theorem slice_moment (j : ℕ) (a : ℝ) : b.c * (∫ x, b.slice j a x ∂standardG) = b.D j a := by
  rw [slice,integral_indicator measurableSet_Ioi]
  rfl

theorem slice_step (j : ℕ) (a x : ℝ) :
    x*b.slice j a x = b.t*b.slice j a x + (b.h)⁻¹*b.slice (j+1) a x := by
  by_cases hx : x ∈ Ioi b.t
  · simp only [slice,indicator_of_mem hx,b.factor_step]
    have hp := b.hp
    field_simp
    ring
  · simp [slice,hx]

theorem slice_x_int (j : ℕ) (a : ℝ) :
    Integrable (fun x => x*b.slice j a x) standardG := by
  simp_rw [b.slice_step]
  exact ((b.slice_int j a).const_mul _).add ((b.slice_int (j+1) a).const_mul _)

theorem slice_x (j : ℕ) (a : ℝ) :
    b.c * (∫ x, x*b.slice j a x ∂standardG) = b.t*b.D j a + b.D (j+1) a / b.h := by
  simp_rw [b.slice_step]
  rw [integral_add ((b.slice_int j a).const_mul _) ((b.slice_int (j+1) a).const_mul _),
    integral_const_mul,integral_const_mul,← b.slice_moment,← b.slice_moment (j+1)]
  ring

theorem slice_mean (a : ℝ) :
    b.c * (∫ x, x*b.slice 0 a x ∂standardG) = b.c*phi b.t + a*b.h*b.D 0 a := by
  rw [b.slice_x,b.D_first]
  have hp := b.hp
  field_simp
  ring

theorem reflect_int {f : ℝ → ℝ} (hf : Integrable f standardG) :
    Integrable (fun x => f (-x)) standardG := by
  have hp : MeasurePreserving (fun x : ℝ => -x) standardG standardG :=
    ⟨measurable_neg,by simp [standardG,gaussianReal_map_neg]⟩
  have hm := hf.aestronglyMeasurable
  rw [← hp.map_eq] at hf hm
  exact (integrable_map_measure hm hp.aemeasurable).mp hf

end TailBridge

end
end V8.RealModel
