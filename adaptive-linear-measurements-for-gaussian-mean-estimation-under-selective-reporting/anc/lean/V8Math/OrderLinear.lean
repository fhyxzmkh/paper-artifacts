import V8Math.OrderBias

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Ranks
variable {n : ℕ}

variable {k : ℕ} {τ K : ℝ} {f g : ℝ → ℝ}

theorem entry_bounds (k : ℕ) (i : Fin n) : entry k i ∈ Icc (0:ℝ) 1 := by
  unfold entry
  split <;> simp

theorem average_smul (k : ℕ) (c : ℝ) (f : ℝ → ℝ) (y : Reports n) :
    average k (fun x => c*f x) y = c*average k f y := by
  unfold average total
  simp_rw [mul_left_comm (entry _ _) c,← Finset.mul_sum,mul_div_assoc]

theorem average_add (k : ℕ) (f g : ℝ → ℝ) (y : Reports n) :
    average k (fun x => f x+g x) y = average k f y+average k g y := by
  simp only [average,total,mul_add,Finset.sum_add_distrib,add_div]

theorem average_sub (k : ℕ) (f g : ℝ → ℝ) (y : Reports n) :
    average k (fun x => f x-g x) y = average k f y-average k g y := by
  simp only [average,total,mul_sub,Finset.sum_sub_distrib,sub_div]

theorem Cut.constant (h : Cut n k τ) (c : ℝ) (y : Reports n) :
    average k (fun _ => c) y = c := by
  rw [average,total,← Finset.sum_mul,h.entries,mul_div_cancel_left₀ _ h.kp.ne']

theorem average_abs (k : ℕ) (f : ℝ → ℝ) (y : Reports n) :
    |average k f y| ≤ average k (fun x => |f x|) y := by
  rw [average,average,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun i _ => by
    rw [abs_mul,abs_of_nonneg (entry_bounds k i).1]

theorem average_mono {y : Reports n} (hy : ∀ j, 0 < y j) (k : ℕ)
    (he : ∀ x, 0 < x → f x ≤ g x) :
    average k f y ≤ average k g y := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he _ (hy _)) (entry_bounds k i).1

theorem average_nonneg {y : Reports n} (hy : ∀ j, 0 < y j) (k : ℕ)
    (he : ∀ x, 0 < x → 0 ≤ f x) : 0 ≤ average k f y :=
  div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (entry_bounds k i).1 (he _ (hy _)))
    (Nat.cast_nonneg _)

theorem average_sample {y : Reports n} (hy : ∀ j, 0 < y j) (k : ℕ)
    (he : ∀ x, 0 < x → 0 ≤ f x) :
    average k f y ≤ sampleSum f y/k := by
  rw [← order_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (he _ (hy _)) (entry_bounds k i).2

end Ranks

end
end V8.RealModel
