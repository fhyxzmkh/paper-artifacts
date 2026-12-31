import V8Math.Band

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

/-- Zero counts the number of feedback opportunities before the last batch.
    Thus depthAt l is d_(l+1), and roundWeight l is w_(l+1). -/
def depthAt : ℕ → ℝ → ℝ
  | 0, x => x^2
  | j+1, x => max 1 (Real.log (depthAt j x))

def roundWeight (l : ℕ) (x : ℝ) := x^2 / depthAt l x

variable {x y : ℝ}

theorem depthAt_meas (l : ℕ) : Measurable (depthAt l) := by
  induction l with
  | zero =>
    change Measurable (fun x : ℝ => depthAt 0 x)
    simp only [depthAt]
    fun_prop
  | succ l ih =>
    change Measurable (fun x : ℝ => depthAt (l+1) x)
    simp only [depthAt]
    exact measurable_const.max ih.log

theorem roundWeight_meas (l : ℕ) : Measurable (roundWeight l) :=
  (measurable_id'.pow_const 2).div (depthAt_meas _)

theorem depthAt_one (l : ℕ) (hx : 1 ≤ x) : 1 ≤ depthAt l x := by
  cases l with
  | zero => rw [depthAt];nlinarith
  | succ l => exact le_max_left _ _

theorem depthAt_anti (hx : 1 ≤ x) : Antitone (fun l => depthAt l x) := by
  apply antitone_nat_of_succ_le
  intro l
  have hh := depthAt_one l hx
  exact max_le hh (by linarith [Real.log_le_sub_one_of_pos (show 0 < depthAt l x by linarith)])

theorem depthAt_mono (l : ℕ) (hx : 1 ≤ x) (hxy : x ≤ y) : depthAt l x ≤ depthAt l y := by
  induction l with
  | zero => simp only [depthAt];nlinarith
  | succ l ih =>
    simp only [depthAt]
    exact max_le_max le_rfl (Real.log_le_log (zero_lt_one.trans_le (depthAt_one l hx)) ih)

theorem roundWeight_one (l : ℕ) (hx : 1 ≤ x) : 1 ≤ roundWeight l x := by
  rw [roundWeight,one_le_div (zero_lt_one.trans_le (depthAt_one l hx))]
  exact depthAt_anti hx (Nat.zero_le l)

theorem log_step_ratio (hx : 1 ≤ x) (hxy : x ≤ y) :
    x*max 1 (Real.log y) ≤ y*max 1 (Real.log x) := by
  have hx0 := zero_lt_one.trans_le hx
  have hy := hx0.trans_le hxy
  rw [mul_max_of_nonneg _ _ hx0.le]
  apply max_le
  · exact mul_le_mul hxy (le_max_left _ _) zero_le_one hy.le
  · have hh := Real.log_le_sub_one_of_pos (div_pos hy hx0)
    rw [Real.log_div hy.ne' hx0.ne',le_sub_iff_add_le,le_div_iff₀ hx0] at hh
    have hu := mul_le_mul_of_nonneg_left (le_max_right (1:ℝ) (Real.log x)) hx0.le
    have hl := le_mul_of_one_le_right (sub_nonneg.mpr hxy) (le_max_left (1:ℝ) (Real.log x))
    linarith

theorem roundWeight_mono (l : ℕ) (hx : 1 ≤ x) (hxy : x ≤ y) : roundWeight l x ≤ roundWeight l y := by
  have hy := hx.trans hxy
  have h (l : ℕ) : roundWeight (l+1) x = roundWeight l x * (depthAt l x/depthAt (l+1) x) := by
    unfold roundWeight
    rw [← mul_div_assoc,div_mul_cancel₀ _ (zero_lt_one.trans_le (depthAt_one l hx)).ne']
  have k (l : ℕ) : roundWeight (l+1) y = roundWeight l y * (depthAt l y/depthAt (l+1) y) := by
    unfold roundWeight
    rw [← mul_div_assoc,div_mul_cancel₀ _ (zero_lt_one.trans_le (depthAt_one l hy)).ne']
  induction l with
  | zero =>
    simp only [roundWeight,depthAt,div_self (show x^2 ≠ 0 by nlinarith),
      div_self (show y^2 ≠ 0 by nlinarith),le_refl]
  | succ l ih =>
    rw [h,k]
    have h₁ := zero_lt_one.trans_le (depthAt_one (l+1) hx)
    have h₂ := zero_lt_one.trans_le (depthAt_one (l+1) hy)
    refine mul_le_mul ih ?_ (div_nonneg (zero_le_one.trans (depthAt_one _ hx)) h₁.le)
      (zero_le_one.trans (roundWeight_one _ hy))
    rw [div_le_div_iff₀ h₁ h₂]
    exact log_step_ratio (depthAt_one l hx) (depthAt_mono l hx hxy)

end
end V8.RealModel
