import V8Math.WeakLargeLimit
import V8Math.SamplingLower
import V8Math.SignBudget

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def weakCut := exp (2^82)
def weakTerm (m : ℕ) (ε : ℝ) := ε^2/log (exp 1+m*ε^2)
def weakRate (N m : ℕ) (ε : ℝ) := 1/(N:ℝ)+weakTerm m ε

theorem weakCut_large : exp 1 ≤ weakCut := exp_le_exp.mpr (by norm_num)

theorem weakCut_one : 1 ≤ weakCut :=
  (show (1:ℝ) ≤ exp 1 by linarith [exp_one_gt_d9]).trans weakCut_large

theorem weakLog_one (m : ℕ) (ε : ℝ) : 1 ≤ log (exp 1+m*ε^2) := by
  simpa using log_le_log (exp_pos 1) (le_add_of_nonneg_right
    (show 0 ≤ (m:ℝ)*ε^2 by positivity))

theorem weakTerm_nn (m : ℕ) (ε : ℝ) : 0 ≤ weakTerm m ε :=
  div_nonneg (sq_nonneg _) (zero_le_one.trans (weakLog_one _ _))

theorem weakTerm_le (m : ℕ) (ε : ℝ) : weakTerm m ε ≤ ε^2 :=
  div_le_self (sq_nonneg _) (weakLog_one _ _)

theorem weakRate_nn (N m : ℕ) (ε : ℝ) : 0 ≤ weakRate N m ε :=
  add_nonneg (by positivity) (weakTerm_nn _ _)

theorem weakTerm_small {m : ℕ} {ε : ℝ} (h : m*ε^2 ≤ weakCut) :
    ε^2 ≤ log (exp 1+weakCut)*weakTerm m ε := by
  have hl := zero_lt_one.trans_le (weakLog_one m ε)
  have he : 0 < exp 1+m*ε^2 := by positivity
  have hu := log_le_log he (add_le_add (le_refl _) h)
  apply le_trans _ (mul_le_mul_of_nonneg_right hu (weakTerm_nn _ _))
  rw [weakTerm,mul_div_cancel₀ _ hl.ne']

theorem weakLog_large {T : ℝ} (ht : weakCut ≤ T) :
    2^82 ≤ log T ∧ log T ≤ log (exp 1+T) ∧ log (exp 1+T) ≤ 2*log T := by
  have h₁ := weakCut_large.trans ht
  have hp : 0 < T := (exp_pos _).trans_le h₁
  have hh := log_le_log (exp_pos _) ht
  rw [log_exp] at hh
  refine ⟨hh,log_le_log hp (le_add_of_nonneg_left (exp_pos _).le),?_⟩
  have hh' : exp 1+T ≤ T*T := by nlinarith [exp_one_gt_d9]
  have hl := log_le_log (show 0 < exp 1+T by positivity) hh'
  rwa [log_mul hp.ne' hp.ne',← two_mul] at hl

theorem weakLog_scale {T : ℝ} (ht : weakCut ≤ T) :
    256 ≤ logScale T ∧ 2^81/logScale T^2 ≤ 1/2 ∧ 32/logScale T ≤ 1 := by
  have hs := logScale_sq (weakCut_one.trans ht)
  have h : 2^82 ≤ log T := (weakLog_large ht).1
  have hx : 256 ≤ logScale T := by
    have hh : 0 ≤ logScale T := sqrt_nonneg _
    apply le_of_sq_le_sq _ hh
    linarith
  refine ⟨hx,(div_le_iff₀ (pow_pos (by linarith : 0 < logScale T) 2)).mpr ?_,?_⟩
  · linarith
  · rw [div_le_iff₀ (by linarith : 0 < logScale T)]
    linarith

end
end V8.RealModel
