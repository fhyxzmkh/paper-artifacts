import V8Math.VectorCircle

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem inverse_geometric {r : ℝ} (hr : 1 < r) {n : ℕ} (hn : 2 ≤ n) :
    (∑ j ∈ Finset.Ico 2 n, (1/r^j)^2) ≤ 1/(r^2*(r^2-1)) := by
  have h0 : 0 < r := by linarith
  have h1 : 0 < r^2-1 := by nlinarith
  let f := fun j : ℕ => r^2*(1/r^j)^2
  have e (j : ℕ) : (1/r^j)^2*(r^2-1) = f j-f (j+1) := by
    unfold f
    rw [pow_succ]
    field_simp
    ring
  rw [← div_div,le_div_iff₀ h1,Finset.sum_mul]
  simp_rw [e]
  have hs := Finset.sum_Ico_sub f hn
  rw [Finset.sum_sub_distrib] at hs ⊢
  have hf : f 2 = 1/r^2 := by unfold f;field_simp
  have hh : 0 ≤ f n := by unfold f;positivity
  linarith only [hs,hf,hh]

variable {E : Type*} [NormedAddCommGroup E]

theorem circle_coefficient_tail (v : ℕ → E) {r : ℝ} (hr : 1 < r) {n : ℕ} (hn : 2 ≤ n) :
    ‖∑ j ∈ Finset.Ico 2 n, v j‖^2 ≤
      (∑ j ∈ Finset.Ico 2 n, r^(2*j)*‖v j‖^2)/(r^2*(r^2-1)) := by
  have h0 : 0 < r := by linarith
  have ha := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (Finset.Ico 2 n) v) 2
  have hs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico 2 n)
    (fun j => 1/r^j) (fun j => r^j*‖v j‖)
  have he (j : ℕ) : 1/r^j*(r^j*‖v j‖) = ‖v j‖ := by field_simp
  have hf (j : ℕ) : (r^j*‖v j‖)^2 = r^(2*j)*‖v j‖^2 := by
    rw [mul_pow,← pow_mul,Nat.mul_comm j]
  simp_rw [he,hf] at hs
  refine ha.trans (hs.trans ?_)
  have hh : 0 ≤ ∑ j ∈ Finset.Ico 2 n, r^(2*j)*‖v j‖^2 :=
    Finset.sum_nonneg fun _ _ => by positivity
  exact (mul_le_mul_of_nonneg_right (inverse_geometric hr hn) hh).trans_eq (by ring)

end
end V8.RealModel
