import V8Math.BridgeJ
import V8Math.BridgeInfoBound

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

def jump := b.D 1 1 + b.c*b.dMax
def slopeBudget := b.c*b.kMax

theorem jump_nonneg : 0 ≤ b.jump :=
  add_nonneg (b.D_nonneg _ _) (mul_nonneg b.cp.le b.dMax_nonneg)

theorem slopeBudget_nonneg : 0 ≤ b.slopeBudget := mul_nonneg b.cp.le b.kMax_nonneg

theorem flux_bound {a x : ℝ} (ha : |a| ≤ 1) (hx : x ∈ Icc 0 b.t) :
    |b.flux a x| ≤ b.jump+b.slopeBudget*phi x := by
  have h₀ := b.J0_bounds x
  have h₁ := b.J1_bounds hx.1
  have hd : |b.dp a*b.J0 x| ≤ b.dMax := by
    rw [abs_mul,abs_of_nonneg h₀.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) h₀.2).trans (b.dp_bound ha)
  have hk : |b.kp a*b.J1 x| ≤ b.kMax*phi x := by
    rw [abs_mul,abs_of_nonneg h₁.1,abs_of_nonneg (b.kMin_nonneg.trans (b.kp_bounds ha).1)]
    exact mul_le_mul (b.kp_bounds ha).2 h₁.2 h₁.1 b.kMax_nonneg
  rw [b.flux_center a hx]
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (b.D_nonneg _ _),abs_mul,abs_of_pos b.cp]
  apply (add_le_add (b.D_mono 1 ((le_abs_self a).trans ha))
    (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hd hk)) b.cp.le)).trans_eq
  unfold jump slopeBudget
  ring

def centralMajor (l x : ℝ) :=
  (2*b.jump^2/(b.c*l))*(phi x)⁻¹+(2*b.slopeBudget^2/(b.c*l))*phi x

def centralCost (l : ℝ) :=
  (2*b.jump^2/(b.c*l))*(2/(b.t*phi b.t))+(2*b.slopeBudget^2/(b.c*l))

theorem Safe.speed_major {b : TailBridge} {a l x : ℝ} (hs : b.Safe l)
    (ha : |a| ≤ 1) (hx : x ∈ Icc 0 b.t) :
    b.speed a x^2*b.pdf a x ≤ b.centralMajor l x := by
  have hp := hs.pdf_pos ha x
  have hl := hs.pos
  have hf := phi_pos x
  have hc := b.cp
  have h₁ : b.c*l*phi x ≤ b.pdf a x :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hs.floor a ha x (by rw [abs_of_nonneg hx.1];exact hx.2)) hc.le) hf.le
  have hh := pow_le_pow_left₀ (abs_nonneg _) (b.flux_bound ha hx) 2
  rw [sq_abs] at hh
  have he : b.flux a x^2 ≤ 2*b.jump^2+2*(b.slopeBudget*phi x)^2 := by
    linarith only [hh,sq_nonneg (b.jump-b.slopeBudget*phi x)]
  rw [speed,show (b.flux a x/b.pdf a x)^2*b.pdf a x = b.flux a x^2/b.pdf a x by field_simp]
  apply (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) h₁).trans
  apply (div_le_div_of_nonneg_right he (by positivity : 0 ≤ b.c*l*phi x)).trans_eq
  unfold centralMajor
  field_simp

end TailBridge

end
end V8.RealModel
