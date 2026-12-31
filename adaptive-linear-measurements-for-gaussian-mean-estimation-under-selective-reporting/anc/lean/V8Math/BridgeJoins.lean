import V8Math.BridgePieces

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

open scoped Topology

theorem stable_right (x c : ℝ) : ∀ᶠ y in 𝓝[≥] x, (y < c ↔ x < c) := by
  rcases lt_or_ge x c with h|h
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with y hy
    exact iff_of_true hy h
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact iff_of_false (not_lt.mpr (h.trans hy)) (not_lt.mpr h)

theorem stable_both {x c : ℝ} (hx : x ≠ c) : ∀ᶠ y in 𝓝 x, (y < c ↔ x < c) := by
  rcases lt_or_gt_of_ne hx with h|h
  · filter_upwards [Iio_mem_nhds h] with y hy
    exact iff_of_true hy h
  filter_upwards [Ioi_mem_nhds h] with y hy
  exact iff_of_false (not_lt.mpr (mem_Ioi.mp hy).le) (not_lt.mpr h.le)

theorem weight_right_deriv (a x : ℝ) :
    HasDerivWithinAt (b.weight a) (b.slope a x) (Ici x) x := by
  apply (b.piece_deriv a x).hasDerivWithinAt.congr_of_eventuallyEq _ (b.piece_eq a x)
  filter_upwards [stable_right x (-b.t),stable_right x 0,stable_right x b.t] with y h₁ h₂ h₃
  rw [b.piece_eq a y]
  simp only [piece,h₁,h₂,h₃]

theorem weight_full_deriv (a : ℝ) : ∀ᵐ x, HasDerivAt (b.weight a) (b.slope a x) x := by
  have hn (y : ℝ) : ∀ᵐ x, x ≠ y := by rw [ae_iff]; simp
  filter_upwards [hn (-b.t),hn 0,hn b.t] with x hx h0 ht
  apply (b.piece_deriv a x).congr_of_eventuallyEq
  filter_upwards [stable_both hx,stable_both h0,stable_both ht] with y h₁ h₂ h₃
  rw [b.piece_eq a y]
  simp only [piece,h₁,h₂,h₃]

def space (a x : ℝ) := b.slope a x / b.weight a x - x

theorem space_meas (a : ℝ) : Measurable (b.space a) :=
  ((b.slope_meas _).div (b.weight_moments a).meas).sub measurable_id

theorem Safe.space_deriv {b : TailBridge} {l a x : ℝ} {s : Set ℝ} (hs : b.Safe l)
    (ha : |a| ≤ 1) (hd : HasDerivWithinAt (b.weight a) (b.slope a x) s x) :
    HasDerivWithinAt (b.pdf a) (b.space a x*b.pdf a x) s x := by
  convert (hd.const_mul b.c).mul (dphi x).hasDerivWithinAt using 1
  · rfl
  have hw := hs.positive ha x
  simp only [space,pdf,rel]
  field_simp
  ring

end TailBridge

end
end V8.RealModel
