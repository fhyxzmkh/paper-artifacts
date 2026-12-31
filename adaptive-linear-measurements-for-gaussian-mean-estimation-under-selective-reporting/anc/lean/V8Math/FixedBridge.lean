import V8Math.BridgeWideBudget

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open TailBridge

def starBudget (ε u : ℝ) :=
  √(2*π)/(2*exp 1*base ε*(radius ε)^2)*u^3*exp (u^2/2)

def FixedSite (m : ℕ) (ε t : ℝ) :=
  0 < t ∧ 2*m*base ε*(radius ε)^2*phi t = t^3

variable {ε t : ℝ} {m : ℕ}

theorem base_positive (he : ε ∈ Ioc (0:ℝ) (1/2)) : 0 < base ε := by
  rw [← center_exp he]
  exact exp_pos _

theorem star_positive (he : ε ∈ Ioc (0:ℝ) (1/2)) (ht : 0 < t) :
    0 < starBudget ε t := by
  have hp := base_positive he
  have ha := (radius_bounds he.1 he.2).1
  unfold starBudget
  positivity

theorem fixed_bridge (he : ε ∈ Ioc (0:ℝ) (1/2)) (ht : 128 ≤ t) :
    ∃ b : TailBridge, b.Wide ε ∧ b.t = t ∧ b.h = radius ε/t := by
  have hp : 0 < t := by linarith
  let h := radius ε/t
  refine ⟨⟨t,h,exp (center ε-h^2/2),hp,div_pos (radius_bounds he.1 he.2).1 hp,exp_pos _⟩,
    ⟨he,⟨⟨he.1.le,he.2⟩,div_mul_cancel₀ _ hp.ne',rfl⟩,ht⟩,rfl,rfl⟩

theorem fixed_bridge_risk (he : ε ∈ Ioc (0:ℝ) (1/2)) (ht : 128 ≤ t) (N m : ℕ) :
    (radius ε/t)^2*(1-ceiling ε t*m) ≤ fixedMinimax N m ε := by
  obtain ⟨b,w,rfl,e⟩ := fixed_bridge he ht
  rw [← e]
  exact w.fixed N m

theorem FixedSite.info (hs : FixedSite m ε t) : leading ε t*m = 2/t^2 := by
  have ht := hs.1
  unfold leading
  field_simp
  linarith only [hs.2]

theorem fixed_sharp_lower (he : ε ∈ Ioc (0:ℝ) (1/2)) (ht : 128 ≤ t)
    (hs : FixedSite m ε t) (N : ℕ) :
    (radius ε)^2*(1/t^2-2/t^4-128/t^6) ≤ fixedMinimax N m ε := by
  apply le_trans _ (fixed_bridge_risk he ht N m)
  rw [ceiling,mul_right_comm (leading _ _) _ (m:ℝ),hs.info]
  have hp := hs.1
  apply le_of_eq
  field_simp
  ring

end
end V8.RealModel
