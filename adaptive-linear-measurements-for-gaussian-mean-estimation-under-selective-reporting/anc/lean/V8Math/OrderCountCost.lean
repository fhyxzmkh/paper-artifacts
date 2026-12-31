import V8Math.OrderCount

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Ranks
variable {n : ℕ}

def countError (n : ℕ) (τ : ℝ) (y : Reports n) := sampleSum (cutHit τ) y - n*τ

theorem countError_eq (n : ℕ) (τ : ℝ) (y : Reports n) :
    countError n τ y = ∑ i, centeredHit τ (y i) := by
  simp [countError,centeredHit,sampleSum,Finset.sum_sub_distrib]

theorem countError_lp (n : ℕ) {τ : ℝ} (ht : τ ∈ Icc (0:ℝ) 1) :
    FourthLp (countError n τ) (uniformSample n) := by
  rw [show countError n τ = fun y => ∑ i, centeredHit τ (y i) by funext;apply countError_eq]
  exact copies_fourLp (centeredHit_lp ht) n

theorem countError_fourth (n : ℕ) {τ : ℝ} (ht : τ ∈ Icc (0:ℝ) 1) :
    (∫ y, countError n τ y^4 ∂uniformSample n) ≤ n*τ+3*(n*τ)^2 := by
  simp_rw [countError_eq,uniformSample]
  have hh := copies_fourth (centeredHit_meas _) (centeredHit_lp ht) (centeredHit_mean ht) n
  apply hh.trans_le
  apply add_le_add (mul_le_mul_of_nonneg_left (centeredHit_four ht) (Nat.cast_nonneg _))
  have hu := pow_le_pow_left₀ (integral_nonneg fun _ => sq_nonneg _) (centeredHit_second ht) 2
  apply le_trans _ (show 3*(n:ℝ)*n*τ^2 = 3*(n*τ)^2 by ring).le
  exact mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity)) hu
    (sq_nonneg _) (by positivity)

theorem countError_cut {k : ℕ} {τ : ℝ} (ht : τ ∈ Icc (0:ℝ) 1)
    (hk : (k:ℝ) = n*τ) (hp : 0 < k) :
    (∫ y, countError n τ y^4 ∂uniformSample n) ≤ 4*(k:ℝ)^2 := by
  have hh := countError_fourth n ht
  rw [← hk] at hh
  have h1 : 1 ≤ (k:ℝ) := by exact_mod_cast hp
  exact hh.trans (by nlinarith)

end Ranks

end
end V8.RealModel
