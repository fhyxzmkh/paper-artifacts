import V8Math.SignArc

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def sumCorr (d : ℝ) := 1/√d

variable {d : ℝ}
theorem sumCorr_sq (hd : 2 ≤ d) : sumCorr d ^ 2 = 1/d := by
  rw [sumCorr,div_pow,one_pow,Real.sq_sqrt (by linarith)]

theorem sumCorr_small (hd : 2 ≤ d) : |sumCorr d| < 0.8 := by
  have h : 1/d ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hd
  nlinarith [sumCorr_sq hd,sq_abs (sumCorr d),abs_nonneg (sumCorr d)]

theorem sumCorr_sd (hd : 2 ≤ d) : corrSd (sumCorr d) = √(d-1)/√d := by
  have hp : 0 < d := by linarith
  rw [corrSd,sumCorr_sq hd,show 1-1/d = (d-1)/d by field_simp,Real.sqrt_div (by linarith)]

theorem sumCorr_arg (hd : 2 ≤ d) (x : ℝ) :
    corrArg 0 (sumCorr d) x = x/√(d-1) := by
  have hp : 0 < d := by linarith
  have hm : 0 < d-1 := by linarith
  rw [corrArg,sumCorr_sd hd,sumCorr]
  field_simp
  ring

theorem capScore_tail (n : ℕ) (x : ℝ) :
    capScore n x = capBiasUnit*√n*x - n*oddGaussianTail (x/√(n-1:ℝ)) := by
  rw [capScore,oddGaussianTail,standardG_tail_symmetry]
  ring

theorem capScore_formula {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    capScore n x = n*(capBiasUnit*sumCorr n*x - smoothSign 0 (sumCorr n) x) := by
  have hd : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have he : (n:ℝ)*sumCorr n = √n := by
    rw [sumCorr,mul_one_div,div_eq_iff (by positivity),← sq,Real.sq_sqrt hp.le]
  rw [capScore_tail,smoothSign,sumCorr_arg hd]
  linear_combination (-capBiasUnit*x)*he

theorem capScore_average {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    capScore n x = n * gaussianAverage (sumCorr n) (corrSd (sumCorr n)) rawSignScore x := by
  have hd : (2:ℝ) ≤ n := by exact_mod_cast hn
  rw [capScore_formula hn,gaussianAverage,
    rawSignScore_expectation _ (corrSd_pos (sumCorr_small hd).le),smoothSign,corrArg,zero_add]
  ring

theorem capScore_second {n : ℕ} (hn : 2 ≤ n) :
    (∫ x, capScore n x ^ 2 ∂standardG) =
      (2*(n:ℝ)^2/π)*(Real.arcsin (1/(n:ℝ))-1/(n:ℝ)) := by
  have hd : (2:ℝ) ≤ n := by exact_mod_cast hn
  simp_rw [capScore_formula hn,mul_pow]
  rw [integral_const_mul,smoothSign_residual (sumCorr_small hd),sumCorr_sq hd]
  ring

theorem capScore_two (x : ℝ) :
    capScore 2 x = 2*(halfUnit*x-oddGaussianTail x) := by
  have he : √(2:ℝ) = 2*halfNoise := by
    have h := halfNoise_pos
    apply le_antisymm <;> apply le_of_sq_le_sq <;>
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), halfNoise_square,Real.sqrt_nonneg (2:ℝ)]
  rw [capScore_tail,halfUnit]
  norm_num
  rw [he]
  ring

theorem capScore_four (x : ℝ) :
    capScore 4 x = 2*capBiasUnit*x-4*oddGaussianTail (x/√3) := by
  rw [capScore_tail]
  have h4 : √(4:ℝ) = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [h4,mul_comm capBiasUnit (2:ℝ)]

end
end V8.RealModel
