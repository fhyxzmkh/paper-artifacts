import V8Math.MatchedConvolution
import V8Math.WitnessBounds

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace EqualGroups

def term (D : ℝ) (j : ℕ) :=
  ((10000:ℕ).choose j : ℝ) * D^j * ((j:ℝ)/10000)^(((j*(2+1) : ℕ):ℝ)/2)

theorem term_eq {j : ℕ} (hj : 0 < j) (D : ℝ) :
    term D j = ((10000:ℕ).choose j : ℝ) *
      (D*((j:ℝ)/10000)*√((j:ℝ)/10000))^j := by
  have h : 0 < (j:ℝ)/10000 := by positivity
  have he : ((j*(2+1) : ℕ):ℝ)/2 = (1+1/2)*(j:ℝ) := by push_cast;ring
  rw [term,he,Real.rpow_mul_natCast h.le,Real.rpow_add h,Real.rpow_one,
    ← Real.sqrt_eq_rpow,mul_assoc,mul_assoc,← mul_pow]

theorem first_term (D : ℝ) : term D 1 = D/100 := by
  rw [term_eq (by decide),Nat.choose_one_right,Real.sqrt_div (by positivity),
    show √(10000:ℝ) = 100 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)];norm_num]
  norm_num
  ring

theorem bounded_term {j : ℕ} (hj : 0 < j) (hu : j ≤ 10000) {D : ℝ}
    (hd : 0 ≤ D) (hb : D ≤ 0.31) :
    term D j ≤ 0.85^j * (√((j:ℝ)/10000))^j := by
  have hp : (0:ℝ) < j := by exact_mod_cast hj
  have hc : ((10000:ℕ).choose j : ℝ) ≤ (Real.exp 1 / (j:ℝ) * 10000)^j := by
    have h := Real.sum_choose_le_exp_pow hu
    push_cast at h
    exact (Finset.single_le_sum (fun i _ => Nat.cast_nonneg (Nat.choose 10000 i) (α := ℝ))
      (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans h
  have he : Real.exp 1 * D ≤ 0.85 := by
    exact (mul_le_mul (Real.exp_one_lt_d9.le) hb hd (by norm_num)).trans (by norm_num)
  rw [term_eq hj]
  refine le_trans (mul_le_mul_of_nonneg_right hc (by positivity)) ?_
  rw [← mul_pow,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [← mul_assoc,show Real.exp 1 / (j:ℝ) * 10000 * (D*((j:ℝ)/10000)) = Real.exp 1 * D by
    field_simp]
  exact mul_le_mul_of_nonneg_right he (by positivity)

theorem second_term {D : ℝ} (hd : 0 ≤ D) (hb : D ≤ 0.31) :
    term D 2 ≤ 2*0.85^2/10000 := by
  apply (bounded_term (by decide) (by decide) hd hb).trans
  rw [Real.sq_sqrt (by positivity)]
  norm_num

theorem power_tail {j : ℕ} (hj : 3 ≤ j) (hu : j ≤ 10000) :
    (√((j:ℝ)/10000))^j ≤ (j:ℝ)^2 / 1000000 := by
  have hl : 3 ≤ (j:ℝ) := by exact_mod_cast hj
  have hr : (j:ℝ) ≤ 10000 := by exact_mod_cast hu
  have hp : 0 ≤ (j:ℝ)/10000 := by positivity
  have h : √((j:ℝ)/10000) ≤ 1 := by rw [Real.sqrt_le_iff];constructor <;> linarith
  refine le_trans (pow_le_pow_of_le_one (Real.sqrt_nonneg _) h hj) ?_
  have hsq : √(j:ℝ) ≤ (j:ℝ) := by rw [Real.sqrt_le_iff];constructor <;> nlinarith
  rw [pow_succ,Real.sq_sqrt hp,Real.sqrt_div (by positivity),
    show √(10000:ℝ) = 100 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)];norm_num]
  linarith [mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg j : (0:ℝ) ≤ j)]

end EqualGroups

end
end V8.RealModel
