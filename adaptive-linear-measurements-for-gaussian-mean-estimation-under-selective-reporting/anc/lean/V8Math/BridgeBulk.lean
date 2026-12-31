import V8Math.BridgeBudget
import V8Math.MillDefect
import V8Math.ShapeDelta

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

theorem tent_floor (x : ℝ) : 1-|x|/b.t ≤ b.tent x := le_max_right _ _

theorem B0_bounds : b.c*(1-1/b.t) ≤ b.B 0 ∧ b.B 0 ≤ b.c := by
  simp only [B,pow_zero,one_mul]
  constructor
  · apply mul_le_mul_of_nonneg_left _ b.cp.le
    have hi : Integrable (fun x : ℝ => |x|) standardG :=
      (standardG_memLp.integrable (by norm_num)).abs
    have hh : Integrable (fun x => 1-|x|/b.t) standardG :=
      (integrable_const 1).sub (hi.div_const _)
    have h := integral_mono hh b.tent_moments.int b.tent_floor
    rw [integral_sub (integrable_const _) (hi.div_const _),integral_div,standardG_abs,
      integral_const,probReal_univ,one_smul] at h
    exact (sub_le_sub_left (div_le_div_of_nonneg_right biasUnit_bounds.2.2.2 b.tp.le) _).trans h
  apply mul_le_of_le_one_right b.cp.le
  simpa using integral_mono b.tent_moments.int (integrable_const 1) b.tent_le

theorem B1_bound : b.B 1 ≤ b.c := by
  have hi : Integrable (fun x : ℝ => |x|) standardG :=
    (standardG_memLp.integrable (by norm_num)).abs
  apply mul_le_of_le_one_right b.cp.le
  have hh := integral_mono (b.tent_int 1) hi fun x => by
    rw [pow_one]
    exact mul_le_of_le_one_right (abs_nonneg _) (b.tent_le _)
  rw [standardG_abs] at hh
  exact hh.trans biasUnit_bounds.2.2.2

theorem B2_bounds : b.c*(1-2/b.t) ≤ b.B 2 ∧ b.B 2 ≤ b.c := by
  have hi : Integrable (fun x : ℝ => |x|^3) standardG := by
    simpa only [abs_pow] using (standardG_power_int 3).abs
  have hu : Integrable (fun x => |x|^2) standardG := by
    simpa only [sq_abs] using standardG_memLp.integrable_sq
  have hz : (∫ x, |x|^2 ∂standardG) = 1 := by simp only [sq_abs,standardG_second]
  constructor
  · apply mul_le_mul_of_nonneg_left _ b.cp.le
    have hh : Integrable (fun x => |x|^2-|x|^3/b.t) standardG := hu.sub (hi.div_const _)
    have h := integral_mono hh (b.tent_int 2) (fun x => by
      have hv := mul_le_mul_of_nonneg_left (b.tent_floor x) (sq_nonneg |x|)
      rw [mul_sub,mul_one,← mul_div_assoc,← pow_succ] at hv
      exact hv)
    rw [integral_sub hu (hi.div_const _),integral_div,hz,mill_abs_third] at h
    exact (sub_le_sub_left (div_le_div_of_nonneg_right
      (show 2*capBiasUnit ≤ 2 by linarith [biasUnit_bounds.2.2.2]) b.tp.le) _).trans h
  apply mul_le_of_le_one_right b.cp.le
  exact (integral_mono (b.tent_int 2) hu
    (fun _ => mul_le_of_le_one_right (sq_nonneg _) (b.tent_le _))).trans_eq hz

theorem C_bound : b.C ≤ b.c := by
  have hi := b.tent_integrable 2 2
  simp_rw [sq_abs] at hi
  apply mul_le_of_le_one_right b.cp.le
  exact (integral_mono hi (standardG_power_int 2) (fun x => mul_le_of_le_one_right
    (sq_nonneg _) (pow_le_one₀ (b.tent_ge x) (b.tent_le x)))).trans_eq standardG_second

end TailBridge

end
end V8.RealModel
