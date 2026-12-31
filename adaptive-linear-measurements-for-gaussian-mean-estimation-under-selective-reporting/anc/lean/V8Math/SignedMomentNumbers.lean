import V8Math.SignedDerivative
import V8Math.SignedMoments

open Real Set ProbabilityTheory
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace V8.RealModel
noncomputable section

theorem signed_bias_numeric : capBiasUnit ≤ 0.798 := by
  unfold capBiasUnit
  exact Real.sqrt_le_iff.mpr ⟨by norm_num,(div_le_iff₀ Real.pi_pos).mpr
    (by linarith only [Real.pi_gt_d20])⟩

theorem signed_c_two_numeric : capBiasUnit*√(2:ℝ) ≤ 1.13 := by
  have hs : √(2:ℝ) ≤ 1.415 := Real.sqrt_le_iff.mpr (by constructor <;> norm_num)
  exact (mul_le_mul signed_bias_numeric hs (Real.sqrt_nonneg _) (by norm_num)).trans (by norm_num)

theorem signed_c_four_numeric : capBiasUnit*√(4:ℝ) ≤ 1.596 := by
  rw [show √(4:ℝ) = 2 by rw [show (4:ℝ) = (2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  linarith only [signed_bias_numeric]

theorem signed_slope_numeric {d p cmax r D : ℝ}
    (hp : p ∈ Ioo (0:ℝ) 1) (hc : capBiasUnit*√d ≤ cmax)
    (hr : 0 ≤ r) (hr' : p/2.718 ≤ r^2) (hD : cmax*r/(1-p) ≤ D) :
    signedWeightSlope d p ≤ D := by
  have he : (2.718:ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have hs := Real.sqrt_le_iff.mpr ⟨hr,(div_le_div_of_nonneg_left hp.1.le (by norm_num) he.le).trans hr'⟩
  have hc' : 0 ≤ cmax := (mul_nonneg biasUnit_pos.le (Real.sqrt_nonneg _)).trans hc
  exact (div_le_div_of_nonneg_right (mul_le_mul hc hs (Real.sqrt_nonneg _) hc')
    (sub_nonneg.mpr hp.2.le)).trans hD

theorem signed_slope_two_numeric : signedWeightSlope 2 0.497 ≤ 0.962 := by
  exact signed_slope_numeric (r := 0.428) (by constructor <;> norm_num)
    signed_c_two_numeric (by norm_num) (by norm_num) (by norm_num)

theorem signed_slope_four_numeric : signedWeightSlope 4 0.25 ≤ 0.647 := by
  exact signed_slope_numeric (r := 0.304) (by constructor <;> norm_num)
    signed_c_four_numeric (by norm_num) (by norm_num) (by norm_num)

theorem signed_firstInv_numeric {p r M : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    (hr : 0 < r) (hr' : r^2 ≤ 1-p^2) (hM : 1/((1-p^2)*r)-1 ≤ M) :
    0 ≤ 1/((1-p^2)*√(1-p^2))-1 ∧ 1/((1-p^2)*√(1-p^2))-1 ≤ M := by
  have hpos : 0 < 1-p^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hp.2) (show 0 < 1+p by linarith [hp.1])]
  have hr'' := Real.le_sqrt_of_sq_le hr'
  have hroot : √(1-p^2) ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by nlinarith only [sq_nonneg p]⟩
  have h₀ : (1-p^2)*√(1-p^2) ≤ 1 := (mul_le_of_le_one_right hpos.le hroot).trans (by nlinarith [sq_nonneg p])
  have h₁ : 0 < (1-p^2)*√(1-p^2) := by positivity
  constructor
  · exact sub_nonneg.mpr ((le_div_iff₀ h₁).mpr (by simpa only [one_mul] using h₀))
  · exact (sub_le_sub_right (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hr'' hpos.le)) 1).trans hM

theorem signed_firstInv_two_numeric :
    1/((1-(0.497:ℝ)^2)*√(1-0.497^2))-1 ∈ Icc (0:ℝ) 0.532 := by
  exact signed_firstInv_numeric (r := 0.86775) (by constructor <;> norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem signed_firstInv_four_numeric :
    1/((1-(0.25:ℝ)^2)*√(1-0.25^2))-1 ∈ Icc (0:ℝ) 0.103 := by
  exact signed_firstInv_numeric (r := 0.96824) (by constructor <;> norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem signed_absolute_two_rows :
    (∑ i, |signedContrast4 i|) ≤ 1.521 ∧
      (∑ i, |signedTotal2 i|) ≤ 1.415 ∧ (∑ i, signedTotal2 i) = √(2:ℝ) := by
  have hp : √(0.497:ℝ) ≤ 0.705 := Real.sqrt_le_iff.mpr (by constructor <;> norm_num)
  have hq : √(0.003:ℝ) ≤ 0.055 := Real.sqrt_le_iff.mpr (by constructor <;> norm_num)
  have hs : √((1:ℝ)/2) ≤ 0.7075 := Real.sqrt_le_iff.mpr (by constructor <;> norm_num)
  have hs' : √((1:ℝ)/2)+√(1/2) = √2 := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 1/2 by norm_num),
      Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  simp only [signedContrast4,signedTotal2,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Finset.univ_unique,Finset.sum_singleton,show (default : Fin 1) = 0 from Subsingleton.elim _ _,
    abs_neg,abs_zero,add_zero,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact ⟨by linarith,by linarith,hs'⟩

end
end V8.RealModel
