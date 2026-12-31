import V8Math.BridgeMajor

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

variable {b} {l a : ℝ} (hs : b.Safe l)
include hs

theorem Safe.center_info (ha : |a| ≤ 1) :
    (∫ x in Icc (-b.t) b.t, b.score a x^2*b.pdf a x) ≤ b.corrInfo/l := by
  have hi := hs.real_int ha ((b.score_meas a).pow_const 2) (hs.score_lp ha).integrable_sq
  have hj := (gaussian_integrable_density b.major_stats.1).const_mul (b.c/l)
  apply (setIntegral_mono_on hi.integrableOn hj.integrableOn measurableSet_Icc
    (fun x hx => (hs.score_central ha (abs_le.mpr hx)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (b.major_bound x) (phi_pos _).le)
        (div_nonneg b.cp.le hs.pos.le)))).trans
  apply (setIntegral_le_integral hj (ae_of_all _ fun x => mul_nonneg
    (div_nonneg b.cp.le hs.pos.le) (mul_nonneg (b.major_pos _) (phi_pos _).le))).trans
  rw [integral_const_mul,b.major_mass,← b.major_stats.2]
  exact le_of_eq (by ring)

theorem Safe.info_bound (ha : |a| ≤ 1) :
    (∫ x, b.score a x^2 ∂b.law a) ≤ b.info l := by
  rw [hs.score_split ha,add_comm,info]
  exact add_le_add (b.evenD_high 2 ha) (hs.center_info ha)

end TailBridge

end
end V8.RealModel
