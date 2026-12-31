import V8Math.BridgeWideCost

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

namespace Wide
variable {b} {ε : ℝ} (w : b.Wide ε)
include w

theorem even_sharp : b.evenD 2 1 ≤ leading ε b.t+56*base ε*b.remainder := by
  have h := b.D_mono 2 (by norm_num : (-1:ℝ) ≤ 1)
  have ht := b.tp
  have hp := phi_pos b.t
  have he : b.evenD 2 1 ≤ 2*(2*base ε*b.h^2*phi b.t/b.t^3*(1+14/b.t^2)) := by
    have hu : b.D 2 1 ≤ 2*base ε*b.h^2*phi b.t/b.t^3*(1+14/b.t^2) := by
      apply w.D2_sharp.trans
      gcongr
      exact w.c_le
    unfold evenD
    linarith
  apply he.trans_eq
  rw [w.lead_eq,remainder]
  field_simp
  ring

theorem info_cost : b.info (3/4) ≤ ceiling ε b.t := by
  rw [w.ceiling_eq,info]
  linarith only [w.even_sharp,w.corr,b.remainder_pos,
    mul_le_mul_of_nonneg_right w.base_low b.remainder_pos.le]

theorem speed_cost : b.speedCost (3/4) ≤ 1176*b.remainder := by
  unfold speedCost
  linarith only [w.central_cost,w.tail_cost]

theorem mixed_cost : b.mixed (3/4) ≤ b.weightCost * ceiling ε b.t := by
  have h1 : 2*(2+b.h^2) ≤ 6 := by nlinarith [b.hp,w.h_one]
  have ht := b.tp
  have hp := b.remainder_pos
  have he : b.mixed (3/4) ≤ 6*(1176*b.remainder) :=
    (mul_le_mul_of_nonneg_left w.speed_cost (by positivity : 0 ≤ 2*(2+b.h^2))).trans
      (mul_le_mul_of_nonneg_right h1 (by positivity))
  apply he.trans
  have hc : leading ε b.t ≤ ceiling ε b.t := by
    rw [w.ceiling_eq]
    have := w.base_pos
    exact le_add_of_nonneg_right (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left hc w.w_range.1.le)
  rw [w.lead_eq,weightCost,show 4096/b.t^2*(4*base ε*b.t^2*b.remainder) =
    16384*base ε*b.remainder by field_simp; ring]
  linarith only [mul_le_mul_of_nonneg_right w.base_low hp.le,hp]

theorem budget : b.path.Budget b.weightCost (ceiling ε b.t) :=
  w.safe.budget w.shift w.w_range w.info_cost w.mixed_cost

theorem fixed (N m : ℕ) :
    b.h^2*(1-ceiling ε b.t*m) ≤ fixedMinimax N m ε :=
  w.safe.fixed w.shift w.h_one w.cal w.w_range w.info_cost w.mixed_cost N m

end Wide

end TailBridge

end
end V8.RealModel
