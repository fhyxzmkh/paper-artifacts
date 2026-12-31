import V8Math.OrderParts

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Ranks
variable {n : ℕ}

def spread (n j : ℕ) := moment n j 2 - (moment n j 1)^2

def fourth (n j : ℕ) :=
  moment n j 4 - 4*moment n j 1*moment n j 3 +
  6*moment n j 1^2*moment n j 2 - 3*moment n j 1^4

def cumulant (n j : ℕ) := fourth n j-3*spread n j^2

def step (j : ℕ) := 1/((j:ℝ)+1)

theorem step_pos (j : ℕ) : 0 < step j := by unfold step; positivity

theorem moment_rec (n j p : ℕ) :
    moment n j (p+1) = moment n (j+1) (p+1) +
      ((p:ℝ)+1)*step j*moment n j p := by
  rw [moment_step,step]
  ring

theorem spread_step {j : ℕ} (hj : j ≤ n) :
    spread n j = spread n (j+1) + step j^2 := by
  have h1 : moment n j 1 = moment n (j+1) 1 + step j := first_step hj
  have h2 : moment n j 2 = moment n (j+1) 2 + 2*step j*moment n j 1 := by
    simpa only [Nat.cast_one,one_add_one_eq_two] using moment_rec n j 1
  rw [spread,spread,h2,h1]
  ring

theorem cumulant_step {j : ℕ} (hj : j ≤ n) :
    cumulant n j = cumulant n (j+1) + 6*step j^4 := by
  have h1 : moment n j 1 = moment n (j+1) 1 + step j := first_step hj
  have h2 : moment n j 2 = moment n (j+1) 2 + 2*step j*moment n j 1 := by
    simpa only [Nat.cast_one,one_add_one_eq_two] using moment_rec n j 1
  have h3 : moment n j 3 = moment n (j+1) 3 + 3*step j*moment n j 2 := by
    convert moment_rec n j 2 using 1
    norm_num
  have h4 : moment n j 4 = moment n (j+1) 4 + 4*step j*moment n j 3 := by
    convert moment_rec n j 3 using 1
    norm_num
  unfold cumulant fourth spread
  rw [h4,h3,h2,h1]
  ring

end Ranks

end
end V8.RealModel
