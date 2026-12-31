import V8Math.BridgeRegions

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

def amplitude (a : ℝ) := |b.d a| + b.t * |b.k a|

/-- A uniform lower bound on the central multiplier and a bound on its slope.
    We use different lower bounds for finite and asymptotic arguments. -/
structure Safe (l : ℝ) : Prop where
  pos : 0 < l
  le_one : l ≤ 1
  floor : ∀ a, |a| ≤ 1 → ∀ x, |x| ≤ b.t → l ≤ b.weight a x
  slope : ∀ a, |a| ≤ 1 → b.amplitude a ≤ l*b.h*b.t

theorem amplitude_bound {a : ℝ} (ha : |a| ≤ 1) :
    b.amplitude a ≤ |b.d 1| + b.dMax + b.t*b.k 1 := by
  have h := b.d_bounds ha
  apply add_le_add _ (mul_le_mul_of_nonneg_left (b.k_bound ha) b.tp.le)
  have := b.dMax_nonneg
  rw [abs_le]
  constructor <;> linarith [neg_le_abs (b.d 1),le_abs_self (b.d 1)]

theorem adjust_size (a : ℝ) {x : ℝ} (hx : |x| ≤ b.t) :
    |b.d a-b.k a*x| ≤ b.amplitude a := by
  apply (abs_sub _ _).trans
  rw [abs_mul,mul_comm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hx (abs_nonneg _))

theorem center_size (a : ℝ) {x : ℝ} (hx : |x| ≤ b.t) :
    |b.weight a x - 1| ≤ b.amplitude a*b.tent x := by
  rw [b.weight_inside a hx,add_sub_cancel_left,abs_mul,abs_of_nonneg (b.tent_ge _)]
  exact mul_le_mul_of_nonneg_right (b.adjust_size a hx) (b.tent_ge _)

theorem safe_of_bound {l : ℝ} (hl : 0 < l) (hu : l ≤ 1)
    (h1 : |b.d 1| + b.dMax + b.t*b.k 1 ≤ 1-l)
    (h2 : |b.d 1| + b.dMax + b.t*b.k 1 ≤ l*b.h*b.t) : b.Safe l := by
  refine ⟨hl,hu,?_,fun a ha => (b.amplitude_bound ha).trans h2⟩
  intro a ha x hx
  have h := (b.center_size a hx).trans (mul_le_mul
    ((b.amplitude_bound ha).trans h1) (b.tent_le x)
    (b.tent_ge x) (sub_nonneg.mpr hu))
  linarith [(abs_le.mp h).1]

theorem safe_of_positive (hp : b.k 1*b.t ≤ b.d 1)
    (he : (b.d 1+b.dMax)/b.t+b.k 1 ≤ b.h) : b.Safe 1 := by
  have hd : 0 ≤ b.d 1 := (mul_nonneg b.k_nonneg b.tp.le).trans hp
  refine ⟨zero_lt_one,le_rfl,?_,?_⟩
  · intro a ha x hx
    rw [b.weight_inside a hx]
    have hh := le_abs_self (b.k a*x)
    rw [abs_mul] at hh
    have hm := mul_le_mul (b.k_bound ha) hx (abs_nonneg x) b.k_nonneg
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr
      (hh.trans (hm.trans (hp.trans (b.d_bounds ha).1)))) (b.tent_ge _))
  intro a ha
  apply (b.amplitude_bound ha).trans
  rw [abs_of_nonneg hd,one_mul]
  linarith only [(div_le_iff₀ b.tp).mp (le_sub_iff_add_le.mpr he)]

end TailBridge

end
end V8.RealModel
