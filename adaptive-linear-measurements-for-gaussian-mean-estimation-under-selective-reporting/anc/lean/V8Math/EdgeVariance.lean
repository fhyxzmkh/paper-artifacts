import V8Math.EdgeRadius

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Edge

variable (p : Edge)

def t := p.a/p.B^2
def d := p.ξ*p.h^2
def v := 1-p.d

theorem tp : 0 < p.t := div_pos p.ap (pow_pos p.bp _)

theorem tb : p.t*p.B^2 = p.a := div_mul_cancel₀ _ (pow_pos p.bp 2).ne'

theorem tu : p.t ≤ 0.001 := by
  rw [t,div_le_iff₀ (pow_pos p.bp _)]
  nlinarith [p.au,p.big]

theorem hp : 0 < p.h := by
  have hu : 8/p.B^2 < 1 := (div_lt_iff₀ (pow_pos p.bp 2)).mpr (by nlinarith [p.big])
  exact div_pos (mul_pos (sub_pos.mpr hu) p.ap) p.bp

theorem hb : p.h*p.B = p.a-8*p.t := by
  rw [h,div_mul_cancel₀ _ p.bp.ne',t]
  ring

theorem ha : p.h*p.B ≤ p.a := by linarith [p.hb,p.tp]

theorem hu : p.h ≤ 0.01 := by nlinarith [p.ha,p.au,p.big,p.hp]

theorem ht : p.h^2 ≤ 0.55*p.t := by
  apply le_of_mul_le_mul_right _ (pow_pos p.bp 2)
  have h0 := pow_le_pow_left₀ (mul_pos p.hp p.bp).le p.ha 2
  rw [mul_pow] at h0
  rw [mul_assoc (0.55:ℝ),p.tb]
  exact h0.trans (by nlinarith [p.au,p.ap])

theorem dp : 0 < p.d := mul_pos p.xp (pow_pos p.hp _)

theorem dh : p.d ≤ p.h^2 := mul_le_of_le_one_left (sq_nonneg _) p.xu

theorem dt : p.d ≤ 0.55*p.t := p.dh.trans p.ht

theorem db : p.d*p.B^2 ≤ 0.55*p.a := by
  rw [← p.tb,← mul_assoc]
  exact mul_le_mul_of_nonneg_right p.dt (sq_nonneg _)

theorem vl : 0.99 ≤ p.v := by unfold v;linarith [p.dt,p.tu]

theorem vu : p.v ≤ 1 := by unfold v;linarith [p.dp]

theorem vp : 0 < p.v := by linarith [p.vl]

def ν : NNReal := ⟨p.v,p.vp.le⟩

theorem νp : 0 < p.ν := p.vp

theorem logv : -2*p.d ≤ log p.v ∧ log p.v ≤ 0 := by
  have e := log_le_sub_one_of_pos (inv_pos.mpr p.vp)
  rw [log_inv] at e
  have h : p.v⁻¹ ≤ 1+2*p.d := by
    rw [inv_le_iff_one_le_mul₀ p.vp,v]
    nlinarith [p.dt,p.tu,p.dp]
  exact ⟨by linarith,log_nonpos p.vp.le p.vu⟩

end Edge

end
end V8.RealModel
