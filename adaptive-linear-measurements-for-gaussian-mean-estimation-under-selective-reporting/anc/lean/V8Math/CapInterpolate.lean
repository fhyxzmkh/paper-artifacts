import V8Math.GreenConvex

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {k l q a b δ : ℝ} {f : ℝ → ℂ}

theorem capD_nonneg (f : ℝ → ℂ) (q : ℝ) : 0 ≤ capD f q := Real.sqrt_nonneg _

theorem normalized_capD (hq : 2 ≤ q) (hf : MemLp f 2 standardG)
    (hm : (∫ y, f y ∂standardG) = 0) :
    √(greenRatio f q) = capD f q/q := by
  rw [← normalized_capPhi hq hf hm,Real.sqrt_div (sub_nonneg.mpr (capPhi_ge_one hq hf hm)),
    Real.sqrt_sq (by linarith : 0 ≤ q),capD]

theorem sqrt_rpow_eq {x : ℝ} (hx : 0 ≤ x) (a : ℝ) : √(x^a) = (√x)^a := by
  rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hx,← Real.rpow_mul hx,mul_comm a]

theorem capD_interpolate (hk : 2 ≤ k) (hd : 0 ≤ δ) (hu : δ ≤ 1)
    (hf : MemLp f 2 standardG) (hm : (∫ y, f y ∂standardG) = 0) :
    capD f (k+δ) ≤ (k+δ)/(k^(1-δ)*(k+1)^δ) * (capD f k ^ (1-δ)*capD f (k+1) ^ δ) := by
  have hk' : 0 < k := by linarith
  have hq : 0 < k+δ := by linarith
  have hl : 2 ≤ k+1 := by linarith
  have hi := Real.sqrt_le_sqrt
    (greenRatio_interpolate hk hl (sub_nonneg.mpr hu) hd (by ring) hf hm)
  rw [show (1-δ)*k+δ*(k+1) = k+δ by ring,normalized_capD (by linarith : 2 ≤ k+δ) hf hm,
    Real.sqrt_mul (Real.rpow_nonneg (greenRatio_nonneg _ _) _),
    sqrt_rpow_eq (greenRatio_nonneg _ _),sqrt_rpow_eq (greenRatio_nonneg _ _),
    normalized_capD hk hf hm,normalized_capD hl hf hm,
    Real.div_rpow (capD_nonneg _ _) hk'.le,
    Real.div_rpow (capD_nonneg _ _) (by linarith : 0 ≤ k+1),div_mul_div_comm] at hi
  apply (div_le_iff₀ hq).mp at hi
  exact hi.trans_eq (by ring)

end
end V8.RealModel
