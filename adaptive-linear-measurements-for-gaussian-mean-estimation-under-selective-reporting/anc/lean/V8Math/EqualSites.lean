import V8Math.WitnessBounds
import V8Math.SignMoments

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace EqualGroups

def u := stdPeak
def v := 1-u^2
def w := 2*v-1
def cutoff := u/√(v*w)
def multiplier := v/√w * Real.exp (u^2/w)
def chi := multiplier*(1/4+2*Q cutoff)-1

theorem u_eq : u = (1/2)*capBiasUnit := by
  have he : u = phi 0 := by simp [u,stdPeak,phi_eq]
  linarith [capBiasUnit_density]

theorem u_bounds : 0.3989 < u ∧ u < 0.399 := by
  unfold u
  constructor <;> linarith [peak_interval.1,peak_interval.2]

theorem u_pos : 0 < u := by linarith [u_bounds.1]

theorem v_bounds : 0.84079 < v ∧ v < 0.84088 := by
  unfold v
  constructor <;> nlinarith [u_bounds.1,u_bounds.2]

theorem w_bounds : 0.68158 < w ∧ w < 0.68176 := by
  unfold w
  constructor <;> linarith [v_bounds.1,v_bounds.2]

theorem v_pos : 0 < v := by linarith [v_bounds.1]
theorem w_pos : 0 < w := by linarith [w_bounds.1]

theorem cutoff_lower : 0.526 < cutoff := by
  have hv := v_pos
  have hw := w_pos
  have hh : v*w ≤ 0.84088*0.68176 :=
    mul_le_mul v_bounds.2.le w_bounds.2.le hw.le (by norm_num)
  rw [cutoff,lt_div_iff₀ (by positivity)]
  refine lt_trans ?_ u_bounds.1
  apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  linarith

theorem root_ratio : v/√w < 1.019 := by
  have hw := w_pos
  rw [div_lt_iff₀ (by positivity)]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow,Real.sq_sqrt hw.le]
  linarith [pow_le_pow_left₀ v_pos.le v_bounds.2.le 2,w_bounds.1]

theorem exp_argument : u^2/w < 0.234 := by
  rw [div_lt_iff₀ w_pos]
  linarith [pow_le_pow_left₀ u_pos.le u_bounds.2.le 2,w_bounds.1]

theorem exp_bound : Real.exp 0.234 < 1.264 := by
  have h := expOK_sound 0.234 1 1.264 (by decide +kernel)
  push_cast at h
  exact h.2

theorem multiplier_pos : 0 < multiplier :=
  mul_pos (div_pos v_pos (Real.sqrt_pos_of_pos w_pos)) (Real.exp_pos _)

theorem multiplier_upper : multiplier < 1.019*1.264 :=
  (mul_lt_mul_of_pos_right root_ratio (Real.exp_pos _)).trans
    (mul_lt_mul_of_pos_left ((Real.exp_lt_exp.mpr exp_argument).trans exp_bound) (by norm_num))

theorem q_bound : Q cutoff < 1/2-0.3989*(0.526-0.526^3/6) := by
  let f (t : ℝ) := Q t + u*(t-t^3/6)
  have h (x : ℝ) : HasDerivAt f (-phi x+u*(1-x^2/2)) x := by
    unfold f
    convert (dQ x).add (((hasDerivAt_id' x).sub
      (((hasDerivAt_id' x).pow 3).div_const 6)).const_mul u) using 1
    norm_num
    left
    ring
  have hm : Antitone f := by
    apply antitone_of_hasDerivAt_nonpos h
    intro x
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x^2/2)) u_pos.le
    change -phi x + u*(1-x^2/2) ≤ 0
    rw [phi_eq]
    change - (u * Real.exp _) + _ ≤ _
    linarith
  have he := standardG_tail_symmetry 0
  rw [neg_zero] at he
  have ht := hm (by norm_num : (0:ℝ) ≤ 0.526)
  unfold f at ht
  apply lt_trans (Q_anti cutoff_lower)
  linarith [u_bounds.1]

theorem chi_bound : 1 + chi < 1.095 ∧ √chi < 0.31 := by
  have hq : 1/4+2*Q cutoff ≤ 1.25-2*0.3989*(0.526-0.526^3/6) := by linarith [q_bound]
  have hh := mul_le_mul multiplier_upper.le hq
    (show 0 ≤ 1/4+2*Q cutoff by linarith [Q_pos cutoff]) (by norm_num)
  unfold chi
  constructor
  · linarith
  · rw [Real.sqrt_lt' (by norm_num)]
    linarith

end EqualGroups

end
end V8.RealModel
