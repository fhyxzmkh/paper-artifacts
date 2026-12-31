import V8Math.QuadIntegral

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem quad_single_bounds {t : ℝ} (ht : |t| ≤ 0.022) :
    |quadSingle 1 t| ≤ 1 ∧ |quadSingle 2 t| ≤ 1 := by
  let _ := quad_prob
  rw [← quad_single (Or.inl rfl) ht,← quad_single (Or.inr rfl) ht]
  simp only [pow_one]
  constructor
  · exact (abs_integral_le_integral_abs).trans (millSpare_abs sign_shape.mill ht)
  rw [abs_of_nonneg (integral_nonneg (fun x => sq_nonneg _))]
  exact millSpare_second sign_shape.mill ht

theorem quad_L_bound (w : ℝ) : |quadL (quadSide w) (|w|)| ≤ 1.012^2 := by
  have hm := oddGaussianTail_bound |w|
  rcases quad_side w with h|h <;> rw [quadL,h,quadC,quadD] <;>
    apply abs_le.mpr <;> constructor <;> linarith [abs_le.mp hm]

theorem quad_mean_bound (r : ℝ) : |gainMean r| ≤ 2+1.13*|r| := by
  have hs : √(2:ℝ) ≤ 1.415 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hb := biasUnit_pos
  have hv : √2*capBiasUnit ≤ 1.13 :=
    (mul_le_mul hs biasUnit_upper hb.le (by norm_num)).trans (by norm_num)
  unfold gainMean
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ √2*capBiasUnit),
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [mul_le_mul_of_nonneg_right hv (abs_nonneg r),oddGaussianTail_bound r]

theorem quad_stay_bound {t : ℝ} (ht : |t| ≤ 0.022) (r : ℝ) :
    |quadStay 1 t r| ≤ 3+1.13*|r| ∧ |quadStay 2 t r| ≤ (3+1.13*|r|)^2 := by
  obtain ⟨ha,hb⟩ := quad_single_bounds ht
  have hg := quad_mean_bound r
  constructor
  · simp only [quadStay,ite_true]
    exact (abs_add_le _ _).trans (by linarith only [ha,hg])
  rw [quadStay,ite_eq_right (by decide)]
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  rw [abs_of_nonneg (sq_nonneg _),abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hh := pow_le_pow_left₀ (abs_nonneg _) hg 2
  rw [sq_abs] at hh
  linarith only [hh,hb,mul_le_of_le_one_right (by positivity : 0 ≤ 2*|gainMean r|) ha,hg]

end
end V8.RealModel
