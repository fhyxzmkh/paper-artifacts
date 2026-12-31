import V8Math.GainBlocks
import V8Math.ConditionalSquare

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {n k j : ℕ} {ε q I D : ℝ} {h : ℝ → ℝ}

theorem gain_input_risk (hp : GainRegime n ε) (hh : BandShape h)
    (a : GainAllocation ε k j q I D) :
    Integrable (fun x => gainTotalError ε x^2) (gainInputLaw n k j ε h) ∧
    (∫ x, gainTotalError ε x^2 ∂gainInputLaw n k j ε h) ≤ gainUpper n ε q I D := by
  let _ := hh.prob hp.unit
  have hm := gain_center_bound hp hh a
  obtain ⟨hv,hb⟩ := gain_variance hp hh a
  have hi : Integrable (fun y => gainCenter k j ε h (gainPilot n y)^2+
      gainVariance k j ε h (gainPilot n y)) (pilotLaw n ε h) :=
    hm.lp.integrable_sq.add hv
  have hl (y : Fin n → ℝ) : MemLp (gainBlockError ε (gainPilot n y)) 2 (gainReserveLaw k j ε h) :=
    gainBlock_lp hh hp.unit _
  have hu (y : Fin n → ℝ) := gainBlock_conditional (k := k) (j := j) hh hp.unit (gainPilot n y)
  have me : Measurable (fun x : GainInputs n k j => gainBlockError ε (gainPilot n x.1) x.2) :=
    gainTotalError_meas ε
  have he := conditional_square_upper me hl hi hu
  refine ⟨he.1,he.2.trans ?_⟩
  have ht := pow_le_pow_left₀ (rms_nonneg _ _) hm.bound 2
  rw [rms_sq] at ht
  rw [integral_add hm.lp.integrable_sq hv]
  exact add_le_add ht hb

end
end V8.RealModel
