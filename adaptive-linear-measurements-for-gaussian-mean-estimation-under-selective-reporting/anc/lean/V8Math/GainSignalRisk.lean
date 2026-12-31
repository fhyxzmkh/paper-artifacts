import V8Math.GainVariance

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def gainCenter (k j : ℕ) (ε : ℝ) (h : ℝ → ℝ) (t : ℝ) :=
  t/(capBiasUnit*ε)+(k*ε*gainFirst ε h t+j*ε*singleFirst ε h t)

def gainRadius (n : ℕ) (ε q I D : ℝ) :=
  √(gainBiasBound q I D^2+(1+ε)/(n*(capBiasUnit*ε)^2))

def gainUpper (n : ℕ) (ε q I D : ℝ) :=
  (gainRadius n ε q I D+55*q*ε)^2+q*(I+4*ε)

variable {n k j : ℕ} {ε q I D : ℝ} {h : ℝ → ℝ}

theorem gainNoise_normalized (hp : GainRegime n ε) (hh : BandShape h) :
    let f := fun y => gainNoise n ε h y/(capBiasUnit*ε)
    MemLp f 2 (pilotLaw n ε h) ∧ (∫ y, f y ∂pilotLaw n ε h) = 0 ∧
    (∫ y, f y^2 ∂pilotLaw n ε h) ≤ (1+ε)/(n*(capBiasUnit*ε)^2) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · simpa only [div_eq_inv_mul] using!
      (gainNoise_lp hh hp.unit hp.npos).second.const_mul (capBiasUnit*ε)⁻¹
  · rw [integral_div,gainNoise_mean hh hp.unit hp.npos,zero_div]
  · simp_rw [div_pow]
    rw [integral_div,← div_div]
    exact div_le_div_of_nonneg_right (gainNoise_second hh hp.unit hp.npos) (sq_nonneg _)

theorem gain_leading_bound (hp : GainRegime n ε) (hh : BandShape h)
    (a : GainAllocation ε k j q I D) :
    RmsBound (pilotLaw n ε h) (fun y =>
      gainNoise n ε h y/(capBiasUnit*ε)+gainLeading k j ε h) (gainRadius n ε q I D) := by
  let _ := hh.prob hp.unit
  obtain ⟨hi,hz,hs⟩ := gainNoise_normalized hp hh
  have hb := pow_le_pow_left₀ (abs_nonneg _) (a.bias hh) 2
  rw [sq_abs] at hb
  refine ⟨hi.add (memLp_const _),?_⟩
  apply Real.sqrt_le_sqrt
  simp_rw [show ∀ x : ℝ, x+gainLeading k j ε h=x-(-gainLeading k j ε h) from fun _ => by ring]
  rw [mean_sq_center hi,hz,neg_sq]
  linarith only [hb,hs]

theorem gainCenter_decomp (hp : GainRegime n ε) (k j : ℕ) (h : ℝ → ℝ) (y : Fin n → ℝ) :
    gainCenter k j ε h (gainPilot n y) =
      (gainNoise n ε h y/(capBiasUnit*ε)+gainLeading k j ε h)+
      (k*ε*(gainFirst ε h (gainPilot n y)-ε*gainDerivative gainF h)+
       j*ε*(singleFirst ε h (gainPilot n y)-ε*gainDerivative rawSignScore h)) := by
  have he := hp.pos
  have hb := biasUnit_pos
  unfold gainCenter gainNoise gainLeading gainOffset
  field_simp
  ring

theorem gain_center_bound (hp : GainRegime n ε) (hh : BandShape h)
    (a : GainAllocation ε k j q I D) :
    RmsBound (pilotLaw n ε h) (fun y => gainCenter k j ε h (gainPilot n y))
      (gainRadius n ε q I D+55*q*ε) := by
  have he := hp.pos
  have ht := (gain_mean_error hp hh).scale (k*ε) (by positivity)
  have hu := (single_mean_error hp hh).scale (j*ε) (by positivity)
  simp_rw [gainCenter_decomp hp]
  apply ((gain_leading_bound hp hh a).add (ht.add hu)).relax
  linarith only [mul_le_mul_of_nonneg_right a.weights.1 he.le,
    mul_le_mul_of_nonneg_right a.weights.2.1 he.le]

end
end V8.RealModel
