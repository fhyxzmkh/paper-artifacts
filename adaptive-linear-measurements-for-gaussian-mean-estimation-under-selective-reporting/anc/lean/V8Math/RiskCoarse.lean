import V8Math.GoodConditional
import V8Math.RiskBudget

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {n : ℕ} {ε : ℝ} {h : ℝ → ℝ}

theorem goodRisk_upper (hp : PilotBand n ε) (hh : BandShape h) {u v w a : ℝ}
    (hz : (∫ y, pilotZ n ε y^2 ∂pilotLaw n ε h) ≤ u)
    (hc : (∫ y, pilotZ n ε y*goodA n ε h y ∂goodLaw n ε h) ≤ v)
    (hb : (∫ y, goodB n ε h y ∂goodLaw n ε h) ≤ w)
    (ha : (∫ y, goodA n ε h y^2 ∂goodLaw n ε h) ≤ a) :
    goodRisk n ε h ≤ u+8*ε^2*(2*v+w)+56*ε^4*a := by
  have hi : (∫ y, pilotZ n ε y^2 ∂goodLaw n ε h) ≤ u :=
    (setIntegral_le_integral (pilotZ_lp hp hh).integrable_sq
      (ae_of_all _ fun _ => sq_nonneg _)).trans hz
  rw [goodRisk_eq hp hh]
  exact add_le_add (add_le_add hi (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hc (by norm_num)) hb) (by positivity)))
    (mul_le_mul_of_nonneg_left ha (by positivity))

theorem goodRisk_coarse (hp : PilotBand n ε) (hh : BandShape h) (hr : |shapeBias h| ≤ 0.97) :
    goodRisk n ε h ≤ 0.97^2+1.01*pilotScale n ε+8*ε^2*(2*(1.009*4.5)+1)+56*ε^4*4.5^2 := by
  let _ := hh.prob hp.unit
  have hv := pilotZ_variance hp hh
  rw [mean_sq_center (pilotZ_lp hp hh),pilotZ_mean hp hh] at hv
  have h₀ := pow_le_pow_left₀ (abs_nonneg _) hr 2
  rw [sq_abs] at h₀
  obtain ⟨ha,hb⟩ := good_moments hp hh
  apply goodRisk_upper hp hh
  · linarith only [h₀,hv,mul_le_mul_of_nonneg_right hp.hi hp.scale_pos.le]
  · exact (le_abs_self _).trans ((pilotZ_good hp hh).cross_mean ha)
  · exact (le_abs_self _).trans (hb.mass_mean (goodLaw_le hp hh))
  · rw [← rms_sq]
    exact pow_le_pow_left₀ (rms_nonneg _ _) ha.bound _

end
end V8.RealModel
