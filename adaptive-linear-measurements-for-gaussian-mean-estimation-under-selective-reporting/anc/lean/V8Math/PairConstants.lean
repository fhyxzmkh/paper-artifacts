import V8Math.PairQuadratics

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem half_atan_range :
    Real.arctan halfNoise ∈ Icc (0.615479708:ℝ) 0.615479710 := by
  let r := halfNoise / √(1+halfNoise^2)
  have hr : 0 ≤ r := div_nonneg halfNoise_pos.le (Real.sqrt_nonneg _)
  have he : r^2 = 1/3 := by
    unfold r
    rw [div_pow,Real.sq_sqrt (by positivity),halfNoise_square]
    norm_num
  have h1 : (0.577350269:ℝ) ≤ r := by nlinarith
  have h2 : r ≤ (0.5773502693:ℝ) := by nlinarith
  have hs : Real.sin 0.615479708 ≤ 0.577350269 := by
    apply le_trans (Real.sin_lt_sum_of_pos (by norm_num : (0:ℝ) < 0.615479708)
      (show Odd 7 from ⟨3,rfl⟩)).le
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have ht : 0.5773502693 ≤ Real.sin 0.615479710 := by
    apply le_trans _ (Real.sum_lt_sin_of_pos (by norm_num : (0:ℝ) < 0.615479710)
      (show Even 6 from ⟨3,rfl⟩) (by norm_num)).le
    norm_num [Finset.sum_range_succ,Nat.factorial]
  rw [Real.arctan_eq_arcsin]
  have ha := Real.arcsin_le_arcsin (hs.trans h1)
  have hb := Real.arcsin_le_arcsin (h2.trans ht)
  rw [Real.arcsin_sin (by linarith [Real.pi_gt_d20]) (by linarith [Real.pi_gt_d20])] at ha hb
  exact ⟨ha,hb⟩

theorem pairC_range : pairC ∈ Icc (1.128379167:ℝ) 1.128379168 := by
  have he : pairC^2 = 4/π := by rw [pairC,mul_pow,halfUnit_sq];ring
  have hl : (1.128379167:ℝ)^2 ≤ 4/π := by
    rw [le_div_iff₀ pi_pos];linarith only [Real.pi_lt_d20]
  have hu : 4/π ≤ (1.128379168:ℝ)^2 := by
    rw [div_le_iff₀ pi_pos];linarith only [Real.pi_gt_d20]
  have hp : 0 < pairC := mul_pos (by norm_num) halfUnit_pos
  constructor <;> nlinarith only [he,hl,hu,hp]

theorem pairM₀_range : pairM₀ ∈ Icc (0.88425783:ℝ) 0.88425785 := by
  have he : pairM₀ = 4*(pairC*Real.arctan halfNoise)/π := by
    rw [pairM₀,pairC];ring
  have hl := mul_le_mul pairC_range.1 half_atan_range.1 (by norm_num)
    (by linarith only [pairC_range.1] : 0 ≤ pairC)
  have hu := mul_le_mul pairC_range.2 half_atan_range.2
    (by linarith only [half_atan_range.1]) (by norm_num)
  rw [he,mem_Icc,le_div_iff₀ pi_pos,div_le_iff₀ pi_pos]
  constructor <;> linarith only [hl,hu,Real.pi_gt_d20,Real.pi_lt_d20]

theorem pairM₁_range : pairM₁ ∈ Icc (0.636619772:ℝ) 0.636619773 := by
  rw [pairM₁,mem_Icc,le_div_iff₀ pi_pos,div_le_iff₀ pi_pos]
  constructor <;> linarith only [Real.pi_gt_d20,Real.pi_lt_d20]

theorem pairM₂_range : pairM₂ ∈ Icc (0.67726544:ℝ) 0.67726546 := by
  have he : capBiasUnit^2 = pairM₁ := Real.sq_sqrt (by positivity)
  have hl : 0.79788456 ≤ capBiasUnit := biasUnit_bounds.2.2.1
  have hu : capBiasUnit ≤ 0.797884562 := by nlinarith only [he,pairM₁_range.2]
  unfold pairM₂
  have h1 := pow_le_pow_left₀ (by norm_num) hl 3
  have h2 := pow_le_pow_left₀ biasUnit_pos.le hu 3
  constructor <;> linarith only [h1,h2]

theorem pairStar_range : pairStar ∈ Icc (1.470210387:ℝ) 1.470210389 := by
  have he : √(3:ℝ)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hl : 1.7320508075 ≤ √(3:ℝ) := by nlinarith [Real.sqrt_nonneg (3:ℝ)]
  have hu : √(3:ℝ) ≤ 1.7320508076 := by nlinarith
  have h1 := mul_le_mul Real.pi_gt_d20.le hl (by norm_num) pi_pos.le
  have h2 := mul_le_mul Real.pi_lt_d20.le hu (Real.sqrt_nonneg _) (by norm_num)
  rw [pairStar,mem_Icc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith only [h1,h2]

end
end V8.RealModel
