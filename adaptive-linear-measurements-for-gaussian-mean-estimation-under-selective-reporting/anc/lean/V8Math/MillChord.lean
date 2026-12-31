import V8Math.MillClip

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {n k : ℕ} {h : ℝ → ℝ}

theorem mill_chord {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    √(r^2+0.0112) ≤ 0.106+0.900*r := by
  have h₁ := hr.1
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [hr.2]⟩

theorem mill_pilot_abs (hp : MillPilot n) (hh : BandShape h) (hr : 0 ≤ shapeBias h) :
    (∫ y, |pilotZ n 0.012 y| ∂pilotLaw n 0.012 h) ≤ 0.106+0.900*shapeBias h := by
  let _ := hh.prob mill_band
  have h₁ := (mill_pilot_variance hp hh).trans (mill_var_small hp hr).le
  rw [mean_sq_center (mill_pilot_lp hh _),mill_pilot_mean hp hh] at h₁
  have h₂ : (∫ y, pilotZ n 0.012 y ^ 2 ∂pilotLaw n 0.012 h) ≤ shapeBias h^2+0.0112 :=
    by linarith only [h₁]
  have hi : MemLp (fun y => |pilotZ n 0.012 y|) 2 (pilotLaw n 0.012 h) := (mill_pilot_lp hh n).abs
  have h₃ := integral_cauchy hi (memLp_const 1)
  simp only [mul_one,sq_abs,one_pow,integral_const,probReal_univ,one_smul,Real.sqrt_one] at h₃
  exact (le_abs_self _).trans (h₃.trans ((Real.sqrt_le_sqrt h₂).trans
    (mill_chord ⟨hr,(abs_le.mp hh.bias_bound).2⟩)))

theorem millBudget_range (hk : k ≤ 100) :
    millBudget k ∈ Icc (0:ℝ) 0.0144 := by
  have hx : (k:ℝ) ≤ 100 := by exact_mod_cast hk
  unfold millBudget
  exact ⟨by positivity,by linarith⟩

theorem millBudget_small {q : ℝ} (hq : q ∈ Icc (0:ℝ) 0.0144) :
    69*capBiasUnit*q < 0.80 ∧ 0.106+0.74*q ≤ 0.121 := by
  have hb : capBiasUnit ≤ 0.798 := by nlinarith [biasUnit_bounds.2.1]
  have hs := mul_le_mul hb hq.2 hq.1 (by norm_num)
  exact ⟨by linarith only [hs],by linarith only [hq.2]⟩

end
end V8.RealModel
