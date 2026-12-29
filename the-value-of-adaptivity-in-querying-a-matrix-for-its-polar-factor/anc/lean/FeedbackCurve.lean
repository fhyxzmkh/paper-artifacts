import NuclearTails
import Constants
open Real
namespace Polar
noncomputable section

lemma first_branch {u : ℝ} (hu : 0 < u) (h : u ≤ 1/2) :
    let v := 1 - √(1-2*u)
    √u < √v*(1-v/3)/alpha := by
  intro v
  have h0 := sqrt_nonneg (1-2*u)
  have he := sq_sqrt (show 0 ≤ 1-2*u by linarith)
  have hv : 0 < v := by unfold v; nlinarith
  have hv1 : v ≤ 1 := by unfold v;linarith
  have eq : u = v*(1-v/2) := by unfold v; nlinarith
  have hs : 4/5 * (1-v/2) < (1-v/3)^2 := by
    nlinarith [sq_nonneg (v-1)]
  have hα : alpha^2 < 4/5 := by
    have hh := pow_lt_pow_left₀ (show alpha < 2/√5 from feedback_constant) alpha_pos.le
      (show (2:ℕ) ≠ 0 from by decide)
    rwa [div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 5),show (2:ℝ)^2=4 by norm_num] at hh
  rw [lt_div_iff₀ alpha_pos]
  apply lt_of_pow_lt_pow_left₀ (n:=2) (mul_nonneg (sqrt_nonneg _) (by linarith))
  rw [mul_pow,mul_pow,sq_sqrt hu.le,sq_sqrt hv.le,eq]
  exact lt_trans (mul_lt_mul_of_pos_left hα (by nlinarith))
    (by linarith only [mul_lt_mul_of_pos_left hs hv])

lemma second_branch {u : ℝ} (hu : 1/2 < u) (h : u < 1) :
    √u < π/4 + (1-π/4)*(2*u-1)^((3:ℝ)/4) := by
  have hz : 0 < 2*u-1 := by linarith
  have hz' : 2*u-1 ≤ 1 := by linarith
  have hr : 2*u-1 ≤ (2*u-1)^((3:ℝ)/4) := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge hz hz'
      (show (3:ℝ)/4 ≤ 1 by norm_num)
  have hw : √u ≤ (1+u)/2 := by nlinarith [sq_sqrt (by linarith : 0 ≤ u),sq_nonneg (√u-1)]
  have hp : 0 < 1-π/4 := by linarith [pi_lt_d4]
  linarith [mul_lt_mul_of_pos_right (show 3 < π by linarith [pi_gt_d4])
    (show 0 < 1-u by linarith),mul_le_mul_of_nonneg_left hr hp.le]

def schedule (u : ℝ) :=
  if u ≤ 1/2 then
    let v := 1-√(1-2*u)
    √v*(1-v/3)/alpha
  else π/4 + (1-π/4)*(2*u-1)^((3:ℝ)/4)

theorem schedule_strict {u : ℝ} (hu : 0 < u) (h : u < 1) :
    1 - schedule u < 1 - √u := by
  apply sub_lt_sub_left
  unfold schedule
  split
  · exact first_branch hu (by assumption)
  · exact second_branch (by linarith) h

end
end Polar

#print axioms Polar.first_branch
#print axioms Polar.second_branch
#print axioms Polar.schedule_strict
