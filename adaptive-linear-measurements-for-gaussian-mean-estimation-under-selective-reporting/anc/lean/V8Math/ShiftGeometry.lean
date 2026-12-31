import V8Math.RowBasis
import V8Math.CapConstants
import Mathlib.Tactic.LinearCombination

open Real
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The response of each basis row to a common shift by 1/10. -/
def shiftSlope (b : κ → ι → ℝ) (j : κ) := rowRead (b j) (fun _ => 1/10)
def shiftVector (b : κ → ι → ℝ) := rowMix b (shiftSlope b)
def shiftPower (b : κ → ι → ℝ) := ∑ j, shiftSlope b j ^ 2
def atten (b : κ → ι → ℝ) := (√(1+shiftPower b))⁻¹
def shrink (b : κ → ι → ℝ) := atten b ^ 2/(1+atten b)

theorem shiftPower_nonneg (b : κ → ι → ℝ) : 0 ≤ shiftPower b :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem shiftVector_norm {b : κ → ι → ℝ} (ho : OrthoRows b) :
    ∑ i, shiftVector b i ^ 2 = shiftPower b := ortho_mix_energy ho _

theorem shiftVector_total (b : κ → ι → ℝ) :
    rowRead (shiftVector b) (fun _ => 1/10) = shiftPower b := by
  rw [shiftVector,rowRead_mix]
  simp only [shiftPower,rowRead,shiftSlope,sq]

theorem shiftPower_le {b : κ → ι → ℝ} (ho : OrthoRows b) :
    100*shiftPower b ≤ Fintype.card ι := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (shiftVector b)
    (fun _ => (1:ℝ)/10)
  change rowRead (shiftVector b) (fun _ => 1/10)^2 ≤ _ at h
  rw [shiftVector_total,shiftVector_norm ho,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  rcases (shiftPower_nonneg b).eq_or_lt with hz|hp
  · rw [← hz,mul_zero]; positivity
  · apply le_of_mul_le_mul_left _ hp
    linarith

theorem shiftVector_inner {b : κ → ι → ℝ} (ho : OrthoRows b) (j : κ) :
    (∑ i, shiftVector b i * b j i) = shiftSlope b j := by
  classical
  change rowRead (shiftVector b) (b j) = _
  rw [shiftVector,rowRead_mix]
  unfold OrthoRows at ho
  simp [rowRead,ho]

theorem atten_pos (b : κ → ι → ℝ) : 0 < atten b := by
  have := shiftPower_nonneg b
  unfold atten
  positivity

theorem atten_eq (b : κ → ι → ℝ) : atten b ^ 2 * (1+shiftPower b) = 1 := by
  have := shiftPower_nonneg b
  rw [atten, inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]

theorem atten_sq_le (b : κ → ι → ℝ) : atten b ^ 2 ≤ 1 := by
  nlinarith [atten_eq b,mul_nonneg (sq_nonneg (atten b)) (shiftPower_nonneg b)]

theorem shrink_power (b : κ → ι → ℝ) : shrink b * shiftPower b = 1 - atten b := by
  have := atten_pos b
  rw [shrink,div_mul_eq_mul_div,div_eq_iff (by positivity)]
  nlinarith [atten_eq b]

theorem shrink_factor (b : κ → ι → ℝ) : shrink b * (1+atten b) = atten b ^ 2 := by
  have := atten_pos b
  exact div_mul_cancel₀ _ (by positivity)

theorem shrink_orthogonal (b : κ → ι → ℝ) :
    -2*shrink b + shrink b ^ 2 * shiftPower b + atten b ^ 2 = 0 := by
  linear_combination shrink b * shrink_power b - shrink_factor b

theorem rotation_scale (x : ℝ) (hx : 0 < x) {b : κ → ι → ℝ} (ho : OrthoRows b) :
    let v := atten b / (10 * (x*capBiasUnit))
    100 * capSquare x * v^2 = atten b^2 ∧
      1 ≤ capSquare x * ((Fintype.card ι:ℝ)+100)*v^2 := by
  have hb := biasUnit_pos
  dsimp only
  have h : 100*capSquare x * (atten b / (10*(x*capBiasUnit)))^2 = atten b^2 := by
    unfold capSquare
    field_simp
    ring
  refine ⟨h,?_⟩
  have hh := mul_le_mul_of_nonneg_left (shiftPower_le ho) (sq_nonneg (atten b))
  have e := atten_eq b
  linear_combination hh/100 - e +
    (((Fintype.card ι:ℝ)+100)/100) * (Eq.symm h)

end
end V8.RealModel
