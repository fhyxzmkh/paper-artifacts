import V8Math.GainAllocation

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def gainVariance (k j : ℕ) (ε : ℝ) (h : ℝ → ℝ) (t : ℝ) :=
  k*ε^2*gainSecond ε h t+j*ε^2*singleSecond ε h t

variable {k j n : ℕ} {ε q I D : ℝ} {h : ℝ → ℝ}

theorem gain_power_cost (hp : GainRegime n ε) (hi : 0 ≤ I) (hu : I ≤ 1.13) :
    (1+ε)^3*(I+200*ε^2) ≤ I+4*ε := by
  have he := hp.pos
  have h1 : (1+ε)^3 ≤ 1+3.001*ε := by
    have h2 := pow_le_pow_left₀ he.le hp.upper 2
    linarith only [mul_le_mul_of_nonneg_left hp.upper he.le,mul_le_mul_of_nonneg_left h2 he.le,he]
  have h2 : I+200*ε^2 ≤ I+0.02*ε := by linarith only [mul_le_mul_of_nonneg_left hp.upper he.le]
  refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hu he.le,mul_le_mul_of_nonneg_left hp.upper he.le,he]

theorem gain_variance_cost (hp : GainRegime n ε) (a : GainAllocation ε k j q I D) :
    k*ε^2*((1+ε)^3*(gainInfo+100*ε^2))+j*ε^2*((1+ε)^3*(signVariance+100*ε^2)) ≤
    q*(I+4*ε) := by
  obtain ⟨hk,hj,he⟩ := a.weights
  have hv := hp.pos
  apply le_trans _ (mul_le_mul_of_nonneg_left (gain_power_cost hp a.range.1 a.range.2) a.pos)
  have ht := mul_le_mul_of_nonneg_right (add_le_add hk hj)
    (show 0 ≤ 100*ε^2*(1+ε)^3 by positivity)
  linarith only [ht,congrArg (fun u : ℝ => u*(1+ε)^3) he]

theorem gain_variance (hp : GainRegime n ε) (hh : BandShape h)
    (a : GainAllocation ε k j q I D) :
    Integrable (fun y => gainVariance k j ε h (gainPilot n y)) (pilotLaw n ε h) ∧
    (∫ y, gainVariance k j ε h (gainPilot n y) ∂pilotLaw n ε h) ≤ q*(I+4*ε) := by
  obtain ⟨hi,hu⟩ := gain_second_average hp hh
  obtain ⟨hj,hv⟩ := single_second_average hp hh
  refine ⟨(hi.const_mul _).add (hj.const_mul _),?_⟩
  unfold gainVariance
  rw [integral_add (hi.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left hu (by positivity))
    (mul_le_mul_of_nonneg_left hv (by positivity))).trans (gain_variance_cost hp a)

end
end V8.RealModel
