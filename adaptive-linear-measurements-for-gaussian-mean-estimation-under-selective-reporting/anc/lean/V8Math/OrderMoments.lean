import V8Math.OrderSlope

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Ranks
variable {n : ℕ}

def T (x : ℝ) := -log x
def moment (n j p : ℕ) := ∫ y in Ioi 0, y^p*logDensity n j y

theorem T_meas : Measurable T := Real.measurable_log.neg

theorem T_surv (y : ℝ) : T (surv y) = y := by rw [T,surv,log_exp,neg_neg]

theorem exp_weight_int (p : ℕ) :
    IntegrableOn (fun y => y^p*surv y) (Ioi 0) := by
  have h : DecayBound 1 (fun x => exp (-|x|)) :=
    fun x => by rw [one_mul,abs_of_pos (exp_pos _)]
  apply (h.pow_int (by fun_prop) p).integrableOn.congr_fun _ measurableSet_Ioi
  intro y hy
  simp [surv,abs_of_pos (mem_Ioi.mp hy)]

theorem T_pow_int (p : ℕ) : Integrable (fun x => T x^p) uniformCoin := by
  rw [surv_int]
  simp_rw [T_surv,mul_comm (surv _)]
  exact exp_weight_int p

theorem logDensity_cont (n j : ℕ) : Continuous (logDensity n j) :=
  continuous_iff_continuousAt.mpr fun y => (log_deriv n j y).continuousAt

theorem log_moment_int (n j p : ℕ) :
    IntegrableOn (fun y => y^p*logDensity n j y) (Ioi 0) := by
  have hm : Measurable (fun y => y^p*logDensity n j y) :=
    (measurable_id.pow_const _).mul (logDensity_cont n j).measurable
  apply ((exp_weight_int p).mul_const ((n:ℝ)+1)).mono hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have h := density_range (surv_mem (mem_Ioi.mp hy).le) n j
  rw [logDensity,shape,← mul_assoc,Real.norm_eq_abs,abs_mul,abs_of_nonneg h.1,
    Real.norm_eq_abs,abs_mul _ ((n:ℝ)+1),abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1)]
  exact mul_le_mul_of_nonneg_left h.2 (abs_nonneg _)

theorem moment_coin (n j p : ℕ) :
    moment n j p = ∫ x, T x^p*density n j x ∂uniformCoin := by
  rw [surv_change]
  simp_rw [T_surv,mul_left_comm (surv _) (_^p)]
  rfl

theorem moment_zero {j : ℕ} (hj : j ≤ n) : moment n j 0 = 1 := by
  simp only [moment_coin,pow_zero,one_mul,density_mass _ hj]

theorem moment_end (p : ℕ) (n : ℕ) : moment n (n+1) p = 0 := by
  simp [moment_coin,density_zero _ (Nat.lt_succ_self n)]

theorem order_moment (i : Fin (n+1)) (p : ℕ) :
    Integrable (fun y => T (order i y)^p) (uniformSample (n+1)) ∧
    (∫ y, T (order i y)^p ∂uniformSample (n+1)) = moment n i.val p := by
  rw [moment_coin]
  exact order_eval i (T_meas.pow_const _) (T_pow_int p)

end Ranks

end
end V8.RealModel
