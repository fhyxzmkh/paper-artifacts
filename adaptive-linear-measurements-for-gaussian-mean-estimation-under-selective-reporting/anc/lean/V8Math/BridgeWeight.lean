import V8Math.BridgeCenter

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

def weight (a x : ℝ) :=
  1 + b.tailShift a x + b.tailShift (-a) (-x) + b.adjust (b.d a) (b.k a) x

def change (a x : ℝ) :=
  b.slice 1 a x + (-1)*b.slice 1 (-a) (-x) + b.adjust (b.dp a) (b.kp a) x

theorem weight_moments (a : ℝ) : b.Moments (b.weight a) 1 0 := by
  apply (((b.one_moments.add (b.shift_moments a)).add (b.shift_moments (-a)).reflect).add
    (b.adjust_moments (b.d a) (b.k a))).change_bound
  · rw [d,div_mul_cancel₀ _ (b.B_pos 0).ne',evenD]
    ring
  · rw [neg_mul (b.k a),k,div_mul_cancel₀ _ (b.B_pos 2).ne',evenD]
    ring

theorem change_moments (a : ℝ) : b.Moments (b.change a) 0 0 := by
  apply (((b.slice_moments 1 a).add ((b.slice_moments 1 (-a)).reflect.scale (-1))).add
    (b.adjust_moments (b.dp a) (b.kp a))).change_bound
  · rw [dp,div_mul_cancel₀ _ (b.B_pos _).ne',oddD]
    ring
  · rw [neg_mul (b.kp a),kp,div_mul_cancel₀ _ (b.B_pos _).ne',evenD,oddD,
      b.D_next 0,b.D_next 0]
    have hh := b.hp
    push_cast
    field_simp
    ring

theorem weight_neg (a x : ℝ) : b.weight a (-x) = b.weight (-a) x := by
  simp only [weight,adjust,neg_neg,b.tent_neg,b.d_neg,b.k_neg]
  ring

theorem change_neg (a x : ℝ) : b.change a (-x) = -b.change (-a) x := by
  simp only [change,adjust,neg_neg,b.tent_neg,b.dp_neg,b.kp_neg]
  ring

theorem shift_deriv (a x : ℝ) :
    HasDerivAt (fun u => b.tailShift u x) (b.slice 1 a x) a := by
  by_cases hx : x ∈ Ioi b.t
  · simp only [tailShift,slice,indicator_of_mem hx]
    exact (b.factor_deriv 0 x a).add_const _
  · simp [tailShift,slice,hx,hasDerivAt_const]

theorem weight_deriv (a x : ℝ) :
    HasDerivAt (fun u => b.weight u x) (b.change a x) a := by
  have hg := (b.shift_deriv (-a) (-x)).comp a (hasDerivAt_id' a).neg
  have h := (((b.shift_deriv a x).const_add 1).add hg).add
    (((b.d_deriv a).sub ((b.k_deriv a).mul_const x)).mul_const (b.tent x))
  simpa only [change,weight,adjust,mul_neg,mul_one,neg_mul,one_mul,Function.comp_def] using! h

end TailBridge

end
end V8.RealModel
