import V8Math.OrderHarmonic

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Ranks
variable {n : ℕ}

def center (n j : ℕ) := log ((n:ℝ)+1)-log ((j:ℝ)+1)

theorem step_max (j : ℕ) : step j ≤ 1 :=
  (div_le_one (by positivity)).mpr (by simp)

theorem log_step (j : ℕ) :
    step (j+1) ≤ log ((j:ℝ)+1+1)-log ((j:ℝ)+1) ∧
    log ((j:ℝ)+1+1)-log ((j:ℝ)+1) ≤ step j := by
  have hp : (0:ℝ) < j+1 := by positivity
  have hq : (0:ℝ) < j+1+1 := by positivity
  have h₁ := log_le_sub_one_of_pos (div_pos hp hq)
  have h₂ := log_le_sub_one_of_pos (div_pos hq hp)
  rw [log_div hp.ne' hq.ne',show ((j:ℝ)+1)/(j+1+1)-1 = -step (j+1) by
    rw [step,Nat.cast_add,Nat.cast_one];field_simp;ring] at h₁
  rw [log_div hq.ne' hp.ne',show ((j:ℝ)+1+1)/(j+1)-1 = step j by
    unfold step;field_simp;ring] at h₂
  exact ⟨by linarith,h₂⟩

theorem mean_bound {j : ℕ} (hj : j ≤ n) :
    center n j ≤ moment n j 1 ∧ moment n j 1 ≤ center n j+step j := by
  induction hj using Nat.decreasingInduction with
  | self =>
    rw [first_step (le_refl n),moment_end]
    simp only [center,sub_self,zero_add]
    exact ⟨(step_pos n).le,le_rfl⟩
  | of_succ j h ih =>
    have hq : moment n j 1 = moment n (j+1) 1+step j := first_step h.le
    have hh : center n j-center n (j+1) =
        log ((j:ℝ)+1+1)-log ((j:ℝ)+1) := by
      unfold center
      rw [Nat.cast_add,Nat.cast_one]
      ring
    constructor <;> linarith only [hq,hh,ih.1,ih.2,(log_step j).1,(log_step j).2]

theorem center_diff {j : ℕ} (hj : j ≤ n) :
    |moment n j 1-center n j| ≤ step j := by
  rw [abs_of_nonneg (sub_nonneg.mpr (mean_bound hj).1)]
  linarith only [(mean_bound hj).2]

end Ranks

end
end V8.RealModel
