import V8Math.BudgetRounding
import V8Math.PaperSpread
import V8Math.IndividualBatch

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open TailBridge
open scoped Topology

variable {ε u : ℝ} {N m : ℕ}

theorem fixed_necessary (he : ε ∈ Ioc (0:ℝ) (1/2)) (hu : 129 ≤ u)
    (hr : fixedMinimax N m ε ≤ (radius ε/u)^2) :
    spreadFactor u*starBudget ε u ≤ m := by
  obtain ⟨b,w,hb,hh⟩ := fixed_bridge he (spread_site_large hu).1
  have hl := (w.fixed N m).trans hr
  have hd := spread_deficit he hu rfl
  rw [← hh,← hb] at hd
  apply hd.trans
  rw [div_le_iff₀ w.ceiling_pos,mul_comm (m:ℝ),div_pow,sub_le_comm,
    le_div_iff₀ (sq_pos_of_pos b.hp)]
  linarith only [hl]

theorem individual_necessary (he : ε ∈ Ioc (0:ℝ) (1/2)) (hu : 129 ≤ u)
    (hr : individualMinimax N ε ≤ (radius ε/u)^2) :
    spreadFactor u*starBudget ε u ≤ N :=
  fixed_necessary he hu ((fixed_individual N ε).trans_le hr)

theorem fixed_necessary_uniform {ξ : ℝ} (hx : 0 < ξ) :
    ∃ U : ℝ, ∀ u ≥ U, ∀ ε ∈ Ioc (0:ℝ) (1/2), ∀ N m : ℕ,
    fixedMinimax N m ε ≤ (radius ε/u)^2 → (1-ξ)*starBudget ε u ≤ m := by
  obtain ⟨U,hU⟩ := eventually_atTop.1 ((eventually_ge_atTop (129:ℝ)).and
    (spread_limit.eventually (le_mem_nhds (show 1-ξ < 1 by linarith))))
  refine ⟨U,fun u hu ε he N m hr => ?_⟩
  have ht := (hU u hu).1
  exact (mul_le_mul_of_nonneg_right (hU u hu).2 (star_positive he (by linarith)).le).trans
    (fixed_necessary he ht hr)

end
end V8.RealModel
