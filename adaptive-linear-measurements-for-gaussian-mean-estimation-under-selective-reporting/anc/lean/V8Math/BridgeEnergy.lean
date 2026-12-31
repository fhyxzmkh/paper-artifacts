import V8Math.BridgeCenterRate
import V8Math.BridgeTailCost
import V8Math.InverseBell

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

theorem central_estimate {l : ℝ} (hl : 0 < l) :
    IntegrableOn (b.centralMajor l) (Ioc 0 b.t) ∧
    (∫ x in Ioc 0 b.t, b.centralMajor l x) ≤ b.centralCost l := by
  have hi : IntegrableOn (fun x => (phi x)⁻¹) (Ioc 0 b.t) :=
    inv_phi_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hj := hi.const_mul (2*b.jump^2/(b.c*l))
  have hk := int_phi.const_mul (2*b.slopeBudget^2/(b.c*l))
  refine ⟨hj.add hk.integrableOn,?_⟩
  have hp := setIntegral_le_integral (s := Ioc 0 b.t) int_phi (ae_of_all _ fun x => (phi_pos x).le)
  have he : (∫ x, phi x) = 1 := integral_gaussianPDFReal_eq_one 0 (by norm_num : (1:NNReal) ≠ 0)
  rw [he] at hp
  unfold centralMajor centralCost
  rw [integral_add hj hk.integrableOn,integral_const_mul,integral_const_mul]
  have := b.cp
  exact add_le_add (mul_le_mul_of_nonneg_left (inv_phi_integral b.tp) (by positivity))
    (mul_le_of_le_one_right (by positivity) hp)

def speedCost (l : ℝ) := 2*(b.centralCost l+b.tailCost 1)

variable {b} {a l : ℝ} (hs : b.Safe l)
include hs

theorem Safe.speed_half (ha : |a| ≤ 1) (ht : b.h < b.t) :
    (∫ x in Ioi (0:ℝ), b.speed a x^2*b.pdf a x) ≤ b.centralCost l+b.tailCost 1 := by
  have hi := hs.real_int ha ((b.speed_meas a).pow_const 2) (hs.speed_lp ha ht.le).integrable_sq
  rw [b.positive_split hi]
  apply add_le_add
  · apply le_trans _ (b.central_estimate hs.pos).2
    exact setIntegral_mono_on hi.integrableOn (b.central_estimate hs.pos).1 measurableSet_Ioc
      (fun x hx => hs.speed_major ha (Ioc_subset_Icc_self hx))
  · apply le_trans _ (b.tail_mono ((le_abs_self a).trans ha))
    rw [← (b.tail_major_stats a).2]
    exact setIntegral_mono_on hi.integrableOn (b.tail_major_stats a).1 measurableSet_Ioi
      (fun x hx => b.tail_compare ht ((le_abs_self a).trans ha) (mem_Ioi.mp hx).le)

theorem Safe.speed_bound (ha : |a| ≤ 1) (ht : b.h < b.t) :
    (∫ x, b.speed a x^2 ∂b.law a) ≤ b.speedCost l := by
  have hi := hs.real_int ha ((b.speed_meas a).pow_const 2) (hs.speed_lp ha ht.le).integrable_sq
  rw [hs.real_expect ha ((b.speed_meas a).pow_const 2),pair_split hi,speedCost,two_mul]
  simp_rw [b.speed_neg,b.pdf_neg]
  exact add_le_add (hs.speed_half ha ht) (hs.speed_half (by rwa [abs_neg]) ht)

end TailBridge

end
end V8.RealModel
