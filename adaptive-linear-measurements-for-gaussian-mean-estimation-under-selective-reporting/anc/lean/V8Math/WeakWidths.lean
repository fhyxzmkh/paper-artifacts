import V8Math.WeakPrior

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def weakSmooth (m : ℕ) (ε : ℝ) := √(√(m*ε^2))
def weakSlack (N m : ℕ) (ε : ℝ) := √(weakSmooth m ε) + √(1/(N:ℝ))
def weakWidth (N m : ℕ) (ε : ℝ) := √((1/(N:ℝ))/weakSlack N m ε)

variable {N m : ℕ} {ε : ℝ}

theorem weakSmooth_pos (h : BudgetDomain N m ε) : 0 < weakSmooth m ε := by
  have hp := h.2.2.1
  have hm : 0 < (m:ℝ) := by exact_mod_cast h.1
  unfold weakSmooth
  positivity

theorem weakSmooth_power (m : ℕ) (ε : ℝ) : weakSmooth m ε ^4 = m*ε^2 := by
  rw [show (4:ℕ) = 2*2 by norm_num,pow_mul,weakSmooth,
    sq_sqrt (sqrt_nonneg _),sq_sqrt (by positivity)]

theorem weakSlack_pos (h : BudgetDomain N m ε) : 0 < weakSlack N m ε :=
  add_pos_of_pos_of_nonneg (sqrt_pos.mpr (weakSmooth_pos h)) (sqrt_nonneg _)

theorem weakWidth_mem (h : BudgetDomain N m ε) (hn : 16 ≤ N) :
    weakWidth N m ε ∈ Ioc (0:ℝ) (1/2) := by
  have hp : (16:ℝ) ≤ N := by exact_mod_cast hn
  have h0 : (0:ℝ) < N := by linarith
  have hr := weakSlack_pos h
  have hu : 1/(N:ℝ) ≤ (1/4:ℝ)^2 := by rw [div_le_iff₀ h0];linarith
  have hs : √(1/(N:ℝ)) ≤ 1/4 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_sqrt (by positivity)]
    exact hu
  have hl : √(1/(N:ℝ)) ≤ weakSlack N m ε := le_add_of_nonneg_left (sqrt_nonneg _)
  refine ⟨sqrt_pos.mpr (by positivity),le_of_sq_le_sq ?_ (by norm_num)⟩
  rw [weakWidth,sq_sqrt (by positivity),div_le_iff₀ hr]
  linarith [mul_le_mul hs hl (sqrt_nonneg _) (by norm_num),
    sq_sqrt (show 0 ≤ 1/(N:ℝ) by positivity)]

theorem weakWidth_formula (h : BudgetDomain N m ε) :
    weakWidth N m ε ^2 = (1/(N:ℝ))/weakSlack N m ε :=
  Real.sq_sqrt (div_nonneg (by positivity) (weakSlack_pos h).le)

theorem weakSmooth_error (h : BudgetDomain N m ε) :
    √(2^28*m*ε^2/(weakSmooth m ε)^2) = 2^14*weakSmooth m ε := by
  have hp := weakSmooth_pos h
  rw [mul_assoc,← weakSmooth_power]
  have he : 2^28*weakSmooth m ε^4/weakSmooth m ε^2 = (2^14*weakSmooth m ε)^2 := by
    field_simp
  rw [he,sqrt_sq (by positivity)]

theorem weakSlack_smooth (N m : ℕ) (ε : ℝ) :
    weakSmooth m ε ≤ weakSlack N m ε ^2 := by
  have hp : 0 ≤ weakSmooth m ε := sqrt_nonneg _
  rw [weakSlack]
  nlinarith [sqrt_nonneg (weakSmooth m ε),sqrt_nonneg (1/(N:ℝ)),sq_sqrt hp]

end
end V8.RealModel
