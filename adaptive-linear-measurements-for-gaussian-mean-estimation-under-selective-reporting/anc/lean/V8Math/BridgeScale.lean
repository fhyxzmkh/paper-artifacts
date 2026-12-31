import V8Math.BridgeMargins

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

def remainder := b.h^2*phi b.t/b.t^5
def weightCost := 4096/b.t^2
def leading (ε t : ℝ) := 4*base ε*(radius ε)^2*phi t/t^5
def ceiling (ε t : ℝ) := leading ε t*(1+64/t^2)

theorem remainder_pos : 0 < b.remainder :=
  div_pos (mul_pos (sq_pos_of_pos b.hp) (phi_pos _)) (pow_pos b.tp _)

namespace Wide
variable {b} {ε : ℝ} (w : b.Wide ε)
include w

theorem base_low : 0.84 ≤ base ε := w.c_low.trans w.c_le
theorem base_pos : 0 < base ε := b.cp.trans_le w.c_le

theorem lead_eq : leading ε b.t = 4*base ε*b.t^2*b.remainder := by
  rw [leading,← w.cal.width,remainder]
  ring

theorem ceiling_eq : ceiling ε b.t = leading ε b.t+256*base ε*b.remainder := by
  rw [ceiling,w.lead_eq]
  have := b.tp
  field_simp
  ring

theorem ceiling_pos : 0 < ceiling ε b.t := by
  rw [w.ceiling_eq,w.lead_eq]
  have := b.remainder_pos
  have := w.base_pos
  positivity

theorem w_range : b.weightCost ∈ Ioc (0:ℝ) 1 := by
  have := b.tp
  unfold weightCost
  constructor
  · positivity
  rw [div_le_one (by positivity)]
  nlinarith [w.big]

theorem scale_bound (K : ℝ) :
    (K*b.h*phi b.t/b.t)^2 ≤ K^2*b.remainder := by
  have ht := b.tp
  have hh := b.hp
  have hf := phi_pos b.t
  rw [remainder,div_pow,mul_pow]
  rw [show (K*b.h)^2 = K^2*b.h^2 by ring]
  calc
    _ = (K^2*(b.h^2*phi b.t/b.t^5))*(phi b.t*b.t^3) := by field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (w.tiny (by decide))

theorem shortD' : b.dMax ≤ b.h*phi b.t/b.t :=
  w.shortD.trans (div_le_div_of_nonneg_left (mul_nonneg b.hp.le (phi_pos _).le)
    b.tp (by nlinarith [w.big]))

theorem coefs : b.dMax+b.kMax ≤ 8*b.h*phi b.t/b.t := by
  apply (add_le_add w.shortD' w.smallK).trans_eq
  ring

theorem corr : b.corrInfo ≤ 64*b.remainder := by
  have he : b.corrInfo ≤ (b.dMax+b.kMax)^2 := by
    have h₁ := mul_le_of_le_one_right (sq_nonneg b.dMax) (b.B0_bounds.2.trans w.c_one)
    have h₂ := mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) b.dMax_nonneg) b.kMax_nonneg)
      (b.B1_bound.trans w.c_one)
    have h₃ := mul_le_of_le_one_right (sq_nonneg b.kMax) (b.C_bound.trans w.c_one)
    unfold corrInfo
    linarith only [h₁,h₂,h₃]
  apply (he.trans (pow_le_pow_left₀ (add_nonneg b.dMax_nonneg b.kMax_nonneg) w.coefs 2)).trans
  convert w.scale_bound 8 using 1
  norm_num

end Wide

end TailBridge

end
end V8.RealModel
