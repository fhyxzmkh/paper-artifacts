import V8Math.FallingMean

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {k j : ℕ} {s r d a : ℝ}

theorem binomial_comparison (hk : 0 < k) (ha : 0 ≤ a)
    (hd : 0 ≤ d) (hc : (k.descFactorial j:ℝ) ≤ ((k:ℝ)*d)^j)
    (ha' : a ≤ r*((j:ℝ)/k)) (hs : d*r ≤ s) :
    (k.choose j:ℝ)*a^j ≤ seriesTerm s j := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hjf : 0 < (j.factorial:ℝ) := by positivity
  rw [seriesTerm,le_div_iff₀ hjf,mul_comm _ (j.factorial:ℝ),← mul_assoc,
    ← Nat.cast_mul,← Nat.descFactorial_eq_factorial_mul_choose]
  refine (mul_le_mul_of_nonneg_right hc (pow_nonneg ha _)).trans ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ (k:ℝ)*d*(r*((j:ℝ)/k)) := mul_le_mul_of_nonneg_left ha' (by positivity)
    _ = (j:ℝ)*(d*r) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

theorem binomial_basic (hk : 0 < k) (ha : 0 ≤ a)
    (ha' : a ≤ s*((j:ℝ)/k)) : (k.choose j:ℝ)*a^j ≤ seriesTerm s j := by
  apply binomial_comparison hk ha zero_le_one _ ha' (by rw [one_mul])
  rw [mul_one]
  exact_mod_cast Nat.descFactorial_le_pow k j

theorem binomial_sharp (hj : 3 ≤ j) (hjk : j ≤ k) (hs : 0 ≤ s) (ha : 0 ≤ a)
    (ha' : a ≤ s*((j:ℝ)/k)*√(0.02+0.98*((j:ℝ)/k))) :
    (k.choose j:ℝ)*a^j ≤ seriesTerm (0.67*s) j := by
  have hk : 0 < k := by omega
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hl : 0 ≤ (j:ℝ)/k := by positivity
  have hu : (j:ℝ)/k ≤ 1 := (div_le_one hk').mpr (by exact_mod_cast hjk)
  rw [mul_right_comm s] at ha'
  apply binomial_comparison hk ha (by linarith : 0 ≤ 1-((j:ℝ)/k)/3)
    (falling_linear hj hjk) ha'
  rw [mul_comm s,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (shrink_root ⟨hl,hu⟩) hs

theorem falling_two (hk : 1 ≤ k) :
    2*(k.choose 2:ℝ) = (k:ℝ)*((k:ℝ)-1) := by
  have he : k.descFactorial 2 = k * (k-1) := by
    norm_num [Nat.descFactorial,Nat.mul_comm]
  rw [Nat.descFactorial_eq_factorial_mul_choose] at he
  have h := congrArg Nat.cast (α := ℕ) (β := ℝ) he
  simpa [Nat.cast_sub hk,Nat.factorial] using h

theorem binomial_second (hk : 3 ≤ k) (ha : 0 ≤ a)
    (ha' : a ≤ s*(2/(k:ℝ))*√(0.02+0.98*(2/(k:ℝ)))) :
    (k.choose 2:ℝ)*a^2 ≤ 0.92*s^2 := by
  have hk' : 3 ≤ (k:ℝ) := by exact_mod_cast hk
  have hk0 : 0 < (k:ℝ) := by linarith
  have hu : 1/(k:ℝ) ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) hk'
  have h1 : (1-1/(k:ℝ))*(0.02+1.96*(1/(k:ℝ))) ≤ 0.46 := by
    nlinarith [sq_nonneg (1/(k:ℝ)-1/3)]
  have hx := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha ha' 2)
    (show 0 ≤ (k.choose 2:ℝ) by positivity)
  rw [mul_pow _ (√_),Real.sq_sqrt (by positivity)] at hx
  refine hx.trans ?_
  calc
    _ = 2*s^2*((1-1/(k:ℝ))*(0.02+1.96*(1/(k:ℝ)))) := by
      rw [show (k.choose 2:ℝ) = (k:ℝ)*((k:ℝ)-1)/2 by linarith [falling_two (k:=k) (by omega)]]
      field_simp
      ring
    _ ≤ 2*s^2*0.46 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

end
end V8.RealModel
