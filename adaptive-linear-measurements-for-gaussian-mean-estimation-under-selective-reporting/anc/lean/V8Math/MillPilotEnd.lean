import V8Math.MillIntegrate

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {n k : ℕ} {h : ℝ → ℝ}

theorem mill_pilot_end (hp : MillPilot n) (hk : k ≤ 100) (hh : BandShape h) (hr : 0 ≤ shapeBias h) :
    (∫ y, millMajor (millBudget k) (1-shapeBias h) (pilotZ n 0.012 y) ∂pilotLaw n 0.012 h) +
      4*(pilotLaw n 0.012 h).real (millGood n)ᶜ / millUnit^2 ≤
    millEnd (pilotScale n 0.012) (millBudget k) := by
  let _ := hh.prob mill_band
  have hi := mill_pilot_lp hh n
  have ha := mill_pilot_variance hp hh
  rw [mean_sq_center hi,mill_pilot_mean hp hh] at ha
  rw [(mill_major_integral hi _ _).2,mill_pilot_mean hp hh]
  apply le_trans (add_le_add le_rfl (mill_clipped_tail hp hh).le)
  exact mill_average_le (millBudget_range hk) ⟨hr,(abs_le.mp hh.bias_bound).2⟩
    (by linarith only [ha]) (mill_var_small hp hr).le (by linarith only [mill_pilot_abs hp hh hr])

theorem mill_pilot_reduce (hp : MillPilot n) (hk : k ≤ 100) (hh : BandShape h) (hr : 0 ≤ shapeBias h)
    {f : (Fin n → ℝ) → ℝ} (hi : Integrable f (pilotLaw n 0.012 h))
    (h₁ : ∀ y ∈ millGood n, f y ≤ millMajor (millBudget k) (1-shapeBias h) (pilotZ n 0.012 y))
    (h₂ : ∀ y, f y ≤ 4/millUnit^2) :
    (∫ y, f y ∂pilotLaw n 0.012 h) ≤ millEnd (pilotScale n 0.012) (millBudget k) := by
  let _ := hh.prob mill_band
  let g := fun y => millMajor (millBudget k) (1-shapeBias h) (pilotZ n 0.012 y)
  have hg : Integrable g (pilotLaw n 0.012 h) := (mill_major_integral (mill_pilot_lp hh n) _ _).1
  let a := (millGood n)ᶜ.indicator (fun _ => 4/millUnit^2)
  have hm := (millGood_meas n).compl
  have ha : Integrable a (pilotLaw n 0.012 h) := (integrable_const _).indicator hm
  have h₃ : ∀ y, f y ≤ g y+a y := by
    intro y
    by_cases hy : y ∈ millGood n
    · rw [show a y = 0 from indicator_of_notMem (notMem_compl_iff.mpr hy) _,add_zero]
      exact h₁ _ hy
    rw [show a y = 4/millUnit^2 from indicator_of_mem (mem_compl hy) _]
    exact (h₂ y).trans (le_add_of_nonneg_left (mill_major_nonneg (millBudget_range hk)
      (sub_nonneg.mpr (abs_le.mp hh.bias_bound).2) _))
  apply (integral_mono hi (hg.add ha) h₃).trans
  rw [integral_add' hg ha]
  unfold a
  rw [integral_indicator_const _ hm,smul_eq_mul,← mul_div_assoc,mul_comm _ (4:ℝ)]
  exact mill_pilot_end hp hk hh hr

end
end V8.RealModel
