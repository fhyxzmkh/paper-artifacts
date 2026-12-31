import V8Math.GroupRead

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem scoreTail_lip {a b d : ℝ} (hb : 0 ≤ b) (hd : 0 < d)
    (hc : b*capBiasUnit ≤ 2*a*d) (x y : ℝ) :
    |(a*x-b*oddGaussianTail (x/d))-(a*y-b*oddGaussianTail (y/d))| ≤ a*|x-y| := by
  let f := fun z => a*z-b*oddGaussianTail (z/d)
  let g := fun z => a-b*tailSlope (z/d)/d
  have hv (z : ℝ) : HasDerivAt f (g z) z := by
    have h : HasDerivAt oddGaussianTail (tailSlope (z/d)) (z/d) := dOddGaussianTail _
    have he := ((hasDerivAt_id' z).const_mul a).sub
      ((h.comp z ((hasDerivAt_id' z).div_const d)).const_mul b)
    unfold f g
    convert he using 1
    · rfl
    · ring
  have hn (z : ℝ) (_ : z ∈ univ) : ‖deriv f z‖ ≤ a := by
    rw [(hv z).deriv,Real.norm_eq_abs]
    unfold g
    have h0 : 0 ≤ b*tailSlope (z/d)/d :=
      div_nonneg (mul_nonneg hb (tailSlope_nonneg _)) hd.le
    have h1 : b*tailSlope (z/d)/d ≤ 2*a :=
      (div_le_iff₀ hd).mpr ((mul_le_mul_of_nonneg_left (tailSlope_bound _) hb).trans hc)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  exact (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hv z).differentiableAt) hn (mem_univ y) (mem_univ x)

theorem rootTwo_low : (1:ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)

theorem twoScore_lip (x y : ℝ) :
    |capScore 2 x-capScore 2 y| ≤ capBiasUnit*√2*|x-y| := by
  have h := biasUnit_pos
  have hc : 2*capBiasUnit ≤ 2*(capBiasUnit*√2)*1 := by
    nlinarith [mul_le_mul_of_nonneg_left rootTwo_low h.le]
  have ht := scoreTail_lip (by norm_num) (by norm_num) hc x y
  rw [capScore_tail,capScore_tail]
  norm_num at ht ⊢
  exact ht

theorem fourScore_lip (x y : ℝ) :
    |capScore 4 x-capScore 4 y| ≤ 2*capBiasUnit*|x-y| := by
  have h := biasUnit_pos
  have hc : 4*capBiasUnit ≤ 2*(2*capBiasUnit)*√3 := by
    nlinarith [mul_le_mul_of_nonneg_left
      (Real.le_sqrt_of_sq_le (by norm_num : (1:ℝ)^2 ≤ 3)) h.le]
  rw [capScore_four,capScore_four]
  exact scoreTail_lip (by norm_num) (by positivity) hc x y

theorem capScore_zero (n : ℕ) : capScore n 0 = 0 := by
  have h := capScore_odd n 0
  rw [neg_zero] at h
  linarith

theorem capTwo_abs (x : ℝ) : |capScore 2 x| ≤ capBiasUnit*√2*|x| := by
  simpa only [capScore_zero,sub_zero] using twoScore_lip x 0

theorem capFour_abs (x : ℝ) : |capScore 4 x| ≤ 2*capBiasUnit*|x| := by
  simpa only [capScore_zero,sub_zero] using fourScore_lip x 0

def splitScore (d q : ℝ) := capScore 2 ((q-d)/√2)+capScore 2 (d/√2)
def spareScore (z q : ℝ) := capScore 4 (q/2)+capScore 2 z

theorem splitScore_lip (d q r : ℝ) :
    |splitScore d q-splitScore d r| ≤ capBiasUnit*|q-r| := by
  unfold splitScore
  rw [add_sub_add_right_eq_sub]
  apply (twoScore_lip _ _).trans
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos (by positivity : (0:ℝ)<√2)]
  exact le_of_eq (by field_simp)

theorem spareScore_lip (z q r : ℝ) :
    |spareScore z q-spareScore z r| ≤ capBiasUnit*|q-r| := by
  unfold spareScore
  rw [add_sub_add_right_eq_sub]
  apply (fourScore_lip _ _).trans
  rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact le_of_eq (by ring)

theorem splitScore_abs (d q : ℝ) : |splitScore d q| ≤ capBiasUnit*|q| := by
  have h0 : splitScore d 0 = 0 := by
    rw [splitScore,zero_sub,neg_div,capScore_odd,neg_add_cancel]
  simpa only [h0,sub_zero] using splitScore_lip d q 0

theorem spareScore_abs (z q : ℝ) : |spareScore z q| ≤ capBiasUnit*|q| + |capScore 2 z| := by
  apply (abs_add_le _ _).trans
  apply add_le_add _ le_rfl
  apply (capFour_abs _).trans
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact le_of_eq (by ring)

end
end V8.RealModel
