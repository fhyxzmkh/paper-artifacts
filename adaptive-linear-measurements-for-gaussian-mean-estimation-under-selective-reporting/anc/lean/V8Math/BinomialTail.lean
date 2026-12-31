import V8Math.CapEnvelope

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def seriesTerm (s : ℝ) (j : ℕ) := ((j:ℝ)*s)^j / (j.factorial:ℝ)

theorem seriesTerm_nonneg {s : ℝ} (hs : 0 ≤ s) (j : ℕ) : 0 ≤ seriesTerm s j := by
  unfold seriesTerm
  positivity

theorem seriesTerm_step {j : ℕ} (hj : 0 < j) {s : ℝ} (hs : 0 ≤ s) :
    seriesTerm s (j+1) ≤ 2.72*s*seriesTerm s j := by
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have hjf : 0 < (j.factorial:ℝ) := by positivity
  have hx := Real.one_add_div_pow_le_exp (m := j) (x := 1) (by linarith)
  have he : (1+1/(j:ℝ))^j ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
  calc
    _ = (1+1/(j:ℝ))^j*s*seriesTerm s j := by
      unfold seriesTerm
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ,
        show ((j:ℝ)+1)*s = (1+1/(j:ℝ))*((j:ℝ)*s) by field_simp]
      rw [mul_pow (1+1/(j:ℝ))]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hs) (seriesTerm_nonneg hs _)

theorem seriesTerm_bound {p k : ℕ} (hp : 0 < p) (hpk : p ≤ k)
    {s : ℝ} (hs : 0 ≤ s) (hu : 2.72*s < 1) :
    (∑ j ∈ Finset.Icc p k, seriesTerm s j) ≤ seriesTerm s p / (1-2.72*s) := by
  rw [le_div_iff₀ (by linarith : 0 < 1-2.72*s)]
  have he : Finset.Icc p k = Finset.Ico p (k+1) := by
    ext i
    simp only [Finset.mem_Icc,Finset.mem_Ico,Nat.lt_succ_iff]
  rw [he,Finset.sum_mul]
  calc
    _ ≤ ∑ j ∈ Finset.Ico p (k+1), (seriesTerm s j - seriesTerm s (j+1)) := by
      apply Finset.sum_le_sum
      intro j hj
      have h := hp.trans_le (Finset.mem_Ico.mp hj).1
      linarith only [seriesTerm_step h hs]
    _ = seriesTerm s p - seriesTerm s (k+1) := by
      have h := Finset.sum_Ico_sub (seriesTerm s) (show p ≤ k+1 by omega)
      rw [Finset.sum_sub_distrib] at h ⊢
      linarith only [h]
    _ ≤ _ := sub_le_self _ (seriesTerm_nonneg hs _)

theorem seriesTerm_two (s : ℝ) : seriesTerm s 2 = 2*s^2 := by
  norm_num [seriesTerm,Nat.factorial]
  ring

theorem seriesTerm_three (s : ℝ) : seriesTerm s 3 = 4.5*s^3 := by
  norm_num [seriesTerm,Nat.factorial]
  ring

end
end V8.RealModel
