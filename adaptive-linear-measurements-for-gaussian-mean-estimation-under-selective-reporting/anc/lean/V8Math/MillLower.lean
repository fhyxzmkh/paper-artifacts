import V8Math.MillStein

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {N p : ℕ} {d : ℝ}

theorem mill_prior_lower (h : MillRange N p d) :
    (millUnit*millJ d)^2*millBracket N p d + (1-millUnit^2-millB d)/(N+100)
      - centerTailCost (0.012*millBeta d) 0.1 ≤ fixedMinimax N p 0.012 := by
  apply center_all_rows (millPlus_band d) (millMinus_band d)
  intro k hk B ho hs ψ mψ bψ
  have hh : MillRange (Fintype.card (Fin N)) p d := by rwa [Fintype.card_fin]
  have hm : Fintype.card (Fin k) ≤ p := by rwa [Fintype.card_fin]
  have hp : CenterAlt (millPlus d) (0.012*millBeta d) (millY 0.012 d/2) :=
    mill_alt mill_small_eps h.D
  have hq : CenterAlt (millMinus d) (0.012*millBeta d) (millY 0.012 d/2) := by
    rw [millMinus_eq];exact hp.reflect
  have hr := mill_rank_payoff hh hs ho hm hp hq mψ bψ
  have hc := mill_stein hh ho hs hm
  simp only [Fintype.card_fin] at hr hc
  have hu := pow_le_pow_left₀ h.shift.1.le h.shift.2.1 2
  apply le_trans _ hr
  apply add_le_add _ le_rfl
  exact mul_le_mul hu (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (by norm_num) h.W_range.1) (sub_nonneg.mpr hc)))
    (by linarith only [h.bracket]) (sq_nonneg _)

theorem mill_lower (h : MillRange N p d) :
    millFloor N p d < fixedMinimax N p 0.012 / millUnit^2 := by
  have ha := h.shift.1.trans_le h.shift.2.1
  have ht := mill_tail_tiny (show |0.012*millBeta d| ≤ 0.01 by
    rw [abs_of_pos ha];linarith only [h.shift.2.2,millUnit_bounds.2])
  have hu := millUnit_pos
  rw [lt_div_iff₀ (sq_pos_of_pos hu)]
  apply lt_of_lt_of_le _ (mill_prior_lower h)
  have he : (1-millUnit^2-millB d)/(millUnit^2*(N+100))*millUnit^2 =
      (1-millUnit^2-millB d)/(N+100) := by field_simp
  rw [millFloor,sub_mul,add_mul,he]
  linarith only [ht]

end
end V8.RealModel
