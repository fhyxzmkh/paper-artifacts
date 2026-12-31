import V8Math.UnitTilt
import V8Math.GaussianNorm

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem normalCoeff_budget {f : ℝ → ℝ} (hf : MemLp f 2 standardG) (S : Finset ℕ) :
    (∑ n ∈ S, |normalCoeff hf n| ^ 2) ≤ gNorm f ^ 2 := by
  simp only [sq_abs]
  rw [gNorm_sq,← (normalCoeff_parseval hf).tsum_eq]
  exact (normalCoeff_parseval hf).summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)

theorem normalCoeff_cauchy {f g : ℝ → ℝ} (hf : MemLp f 2 standardG)
    (hg : MemLp g 2 standardG) (S : Finset ℕ) :
    (∑ n ∈ S, |normalCoeff hf n| * |normalCoeff hg n|) ≤ gNorm f * gNorm g := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun n => |normalCoeff hf n|)
    (fun n => |normalCoeff hg n|)
  apply le_of_sq_le_sq _ (mul_nonneg (gNorm_nonneg _) (gNorm_nonneg _))
  rw [mul_pow]
  exact h.trans (mul_le_mul (normalCoeff_budget hf S) (normalCoeff_budget hg S)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

theorem gaussian_even_centered {f : ℝ → ℝ} (hf : MemLp f 2 standardG)
    (mf : Measurable f) (h0 : (∫ x, f x ∂standardG) = 0) (he : ∀ x, f (-x) = f x) :
    normalCoeff hf 0 = 0 ∧ normalCoeff hf 1 = 0 := by
  refine ⟨(normalCoeff_zero hf).trans h0,(normalCoeff_one hf).trans ?_⟩
  exact integral_odd_standardG (measurable_id.mul mf) (fun x => by
    rw [he,neg_mul])

theorem even_series_bound {f g : ℝ → ℝ} (hf : MemLp f 2 standardG)
    (hg : MemLp g 2 standardG) {ρ A : ℝ} (hr : |ρ| ≤ 1)
    (hz : normalCoeff hf 0 = 0 ∧ normalCoeff hf 1 = 0)
    (hs : HasSum (fun n => ρ^n*normalCoeff hf n*normalCoeff hg n) A) :
    |A| ≤ ρ^2*(gNorm f*gNorm g) := by
  apply le_of_tendsto' hs.abs
  intro S
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left (normalCoeff_cauchy hf hg S) (sq_nonneg ρ)))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  by_cases hn : 2 ≤ n
  · have h := pow_le_pow_of_le_one (abs_nonneg _) hr hn
    rw [sq_abs] at h
    rw [abs_mul,abs_mul,abs_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  rcases (show n=0 ∨ n=1 by omega) with rfl|rfl
  · simp [hz.1]
  · simp [hz.2]

end
end V8.RealModel
