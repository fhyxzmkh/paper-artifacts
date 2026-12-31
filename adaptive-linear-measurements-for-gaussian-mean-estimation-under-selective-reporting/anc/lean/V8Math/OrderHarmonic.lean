import V8Math.OrderCumulant

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Ranks
variable {n : ℕ}

def harmonic (n j p : ℕ) := ∑ i ∈ Finset.Ico j (n+1), step i^p

theorem backwards {j : ℕ} (hj : j ≤ n+1) {f d : ℕ → ℝ}
    (he : f (n+1) = 0) (hr : ∀ i, i ≤ n → f i = f (i+1)+d i) :
    f j = ∑ i ∈ Finset.Ico j (n+1), d i := by
  have h := Finset.sum_Ico_sub (fun i => -f i) hj
  rw [he,neg_zero,zero_sub,neg_neg] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i hi => ?_
  linarith only [hr i (Nat.le_of_lt_succ (Finset.mem_Ico.mp hi).2)]

theorem harmonic_mean {j : ℕ} (hj : j ≤ n+1) : moment n j 1 = harmonic n j 1 := by
  exact backwards (f := fun i => moment n i 1) hj (moment_end 1 n)
    (fun _ hi => by rw [pow_one]; exact first_step hi)

theorem harmonic_spread {j : ℕ} (hj : j ≤ n+1) : spread n j = harmonic n j 2 :=
  backwards hj (by simp [spread,moment_end]) (fun _ h => spread_step h)

theorem harmonic_fourth {j : ℕ} (hj : j ≤ n+1) :
    fourth n j = 3*(harmonic n j 2)^2 + 6*harmonic n j 4 := by
  have h := backwards (f := cumulant n) (d := fun i => 6*step i^4) hj
    (by simp [cumulant,spread,fourth,moment_end]) (fun _ hi => cumulant_step hi)
  rw [← Finset.mul_sum,cumulant,harmonic_spread hj] at h
  unfold harmonic at *
  linarith only [h]

theorem harmonic_nonneg (n j p : ℕ) : 0 ≤ harmonic n j p :=
  Finset.sum_nonneg fun i _ => pow_nonneg (step_pos i).le p

theorem step_gap (i : ℕ) : step i^2 ≤ 2*(step i-step (i+1)) := by
  unfold step
  push_cast
  field_simp
  linarith [(Nat.cast_nonneg (α := ℝ) i)]

theorem harmonic_upper {j : ℕ} (hj : j ≤ n+1) : harmonic n j 2 ≤ 2*step j := by
  apply (Finset.sum_le_sum (s := Finset.Ico j (n+1)) fun i _ => step_gap i).trans
  have h := Finset.sum_Ico_sub (fun i => -step i) hj
  simp only [neg_sub_neg] at h
  rw [← Finset.mul_sum,h]
  linarith [step_pos (n+1)]

theorem fourth_upper {j : ℕ} (hj : j ≤ n+1) : fourth n j ≤ 36*step j^2 := by
  have h1 := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.Ico j (n+1))
    (f := fun i => step i^2) (fun _ _ => sq_nonneg _)
  have h2 := pow_le_pow_left₀ (harmonic_nonneg n j 2) (harmonic_upper hj) 2
  rw [harmonic_fourth hj]
  simp_rw [← pow_mul] at h1
  unfold harmonic at *
  linarith only [h1,h2]

end Ranks

end
end V8.RealModel
