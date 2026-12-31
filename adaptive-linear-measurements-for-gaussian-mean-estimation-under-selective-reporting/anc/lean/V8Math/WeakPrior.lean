import V8Math.MeanExperiment
import V8Math.PriorWorst
import V8Math.WeakLargeLimit

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {N m : ℕ} {ε w s : ℝ}

theorem sign_location (he : ε ∈ Ioc (0:ℝ) (1/2)) (s : ℝ) :
    |√(1-s^2)*(ε*capBiasUnit)| ≤ ε*capBiasUnit := by
  have ht := mul_pos he.1 biasUnit_pos
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _),abs_of_pos ht]
  exact mul_le_of_le_one_left ht.le (sqrt_le_one.mpr (by nlinarith))

theorem weak_prior_bound (q : QueryStrategy N m) (hd : BudgetDomain N m ε)
    (hw : w ∈ Ioc (0:ℝ) (1/2)) (hs : s ∈ Ioc (0:ℝ) (1/2)) :
    w^2/(w^2*N+π^2) + (1-s^2)*(ε*capBiasUnit)^2 ≤
      q.risk ε + 4*(w+ε*capBiasUnit)^2*√(2^28*m*ε^2/s^2) := by
  let L := w+ε*capBiasUnit
  have he := hd.2.2
  have hp : 0 ≤ L := add_nonneg hw.1.le (mul_nonneg he.1.le biasUnit_pos.le)
  have hl : L ≤ 1 := by
    unfold L
    linarith [hw.2,he.2,mul_le_of_le_one_right he.1.le biasUnit_bounds.2.2.2]
  rw [← le_sub_iff_add_le]
  apply normal_prior_worst (q.localMean_meas L) (q.localMean_bdd hp) hw.1
  intro θ hθ
  rw [le_sub_iff_add_le]
  exact q.mean_experiment he hd.1 hs (add_le_add hθ (sign_location he s)) hl

theorem adaptive_prior_bound (hd : BudgetDomain N m ε) (hw : w ∈ Ioc (0:ℝ) (1/2))
    (hs : s ∈ Ioc (0:ℝ) (1/2)) :
    w^2/(w^2*N+π^2) + (1-s^2)*(ε*capBiasUnit)^2 -
      4*(w+ε*capBiasUnit)^2*√(2^28*m*ε^2/s^2) ≤ adaptiveMinimax N m ε := by
  rw [← batch_all]
  exact batch_lower (fun q _ => sub_le_iff_le_add.mpr (weak_prior_bound q hd hw hs))

def weakSmall (N : ℕ) (ε : ℝ) := 1/(N:ℝ)+(ε*capBiasUnit)^2

theorem weakSmall_pos (hn : 1 ≤ N) (ε : ℝ) : 0 < weakSmall N ε := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  unfold weakSmall
  positivity

theorem weakSmall_upper (hd : BudgetDomain N m ε) :
    fixedMinimax N m ε ≤ (1+ε)*weakSmall N ε := by
  have he : ε ∈ Ioc (0:ℝ) 1 := ⟨hd.2.2.1,by linarith [hd.2.2.2]⟩
  rw [← batch_fixed]
  apply ((batch_le_subset N m 1 ε).trans (average_subset (hd.1.trans hd.2.1)
    hd.1 (by norm_num) he)).trans
  unfold weakSmall
  rw [mul_add,← mul_div_assoc,mul_one,mul_comm capBiasUnit]
  linarith [mul_nonneg he.1.le (sq_nonneg (ε*capBiasUnit))]

end
end V8.RealModel
