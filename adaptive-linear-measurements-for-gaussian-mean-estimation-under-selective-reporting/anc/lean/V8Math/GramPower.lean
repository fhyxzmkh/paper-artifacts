import V8Math.CoordinateProjection

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

omit [Fintype ι] in
theorem gramEntry_sq_le (B : κ → ι → ℝ) (i j : ι) :
    (gramEntry B i j)^2 ≤ leverage B i * leverage B j :=
  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (readColumn B i) (readColumn B j)

omit [Fintype ι] in
theorem gramEntry_half {B : κ → ι → ℝ} {i j : ι}
    (hi : leverage B i ≤ 1/2) (hj : leverage B j ≤ 1/2) :
    |gramEntry B i j| ≤ 1/2 := by
  have h0 : 0 ≤ leverage B j := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he := (gramEntry_sq_le B i j).trans (mul_le_mul hi hj h0 (by norm_num))
  nlinarith [sq_abs (gramEntry B i j)]

theorem gramEntry_energy {B : κ → ι → ℝ} (ho : OrthoRows B) (i : ι) :
    ∑ j, (gramEntry B i j)^2 = leverage B i :=
  ortho_mix_energy ho (readColumn B i)

theorem gram_report_energy {B : κ → Option ι → ℝ} (ho : OrthoRows B) :
    (∑ i, ∑ j, gramEntry B (some i) (some j)^2) ≤ reportTrace B := by
  apply Finset.sum_le_sum
  intro i _
  have he := gramEntry_energy ho (some i)
  rw [Fintype.sum_option] at he
  linarith [sq_nonneg (gramEntry B (some i) none)]

theorem gram_power_le {x : ℝ} (hx : |x| ≤ 1/2) {n : ℕ} (hn : 2 ≤ n) :
    x^n ≤ 4*(1/2:ℝ)^n*x^2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  calc
    _ ≤ |x|^(2+k) := by rw [← abs_pow]; exact le_abs_self _
    _ = x^2*|x|^k := by rw [pow_add,sq_abs]
    _ ≤ x^2*(1/2:ℝ)^k := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg x) hx _) (sq_nonneg _)
    _ = _ := by rw [pow_add]; ring

def reportPower (B : κ → Option ι → ℝ) (n : ℕ) :=
  ∑ i, ∑ j, gramEntry B (some i) (some j)^n

theorem reportPower_bound {B : κ → Option ι → ℝ} (ho : OrthoRows B)
    (hl : ∀ i, leverage B (some i) ≤ 1/2) {n : ℕ} (hn : 2 ≤ n) :
    reportPower B n ≤ 4*reportTrace B*(1/2:ℝ)^n := by
  have h := mul_le_mul_of_nonneg_left (gram_report_energy ho)
    (show 0 ≤ 4*(1/2:ℝ)^n by positivity)
  apply le_trans _ (h.trans_eq (by ring))
  simp only [Finset.mul_sum,reportPower]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    gram_power_le (gramEntry_half (hl i) (hl j)) hn

end
end V8.RealModel
