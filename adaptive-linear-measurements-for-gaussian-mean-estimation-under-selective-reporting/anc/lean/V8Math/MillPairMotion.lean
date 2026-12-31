import V8Math.MillPair

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem gainMean_lip (x y : ℝ) :
    |gainMean x-gainMean y| ≤ √2*capBiasUnit*|x-y| := by
  have h (x y : ℝ) (hxy : y ≤ x) :
      |gainMean x-gainMean y| ≤ √2*capBiasUnit*|x-y| := by
    have hh := oddGaussianTail_strictMono.monotone hxy
    have hu := oddGaussianTail_change x y
    rw [abs_of_nonneg (sub_nonneg.mpr hh),abs_of_nonneg (sub_nonneg.mpr hxy)] at hu
    have hr : 1 ≤ √(2:ℝ) := by norm_num
    have hs := mul_le_mul_of_nonneg_right hr (mul_nonneg biasUnit_pos.le (sub_nonneg.mpr hxy))
    rw [abs_of_nonneg (sub_nonneg.mpr hxy),gainMean,gainMean,abs_le]
    constructor <;> linarith
  rcases le_total y x with hxy|hxy
  · exact h x y hxy
  rw [abs_sub_comm,abs_sub_comm x y]
  exact h y x hxy

theorem millSpare_lip (t x y : ℝ) :
    |millSpare t x-millSpare t y| ≤ (1/0.038)*|x-y| := by
  simpa only [millSpare,sub_sub_sub_cancel_right] using millScore_lip (x-t) (y-t)

theorem millNext_lip (t x u y v : ℝ) :
    |millNext t x y v-millNext t u y v| ≤ capBiasUnit*|x-u| := by
  rw [millNext,millNext,add_sub_add_right_eq_sub]
  apply (gainMean_lip _ _).trans
  rw [millPair,millPair,← sub_div,sub_sub_sub_cancel_right,add_sub_add_right_eq_sub,abs_div,
    abs_of_nonneg (sqrt_nonneg _)]
  exact le_of_eq (by field_simp)

theorem millSplit_lip (t x u y : ℝ) :
    |millSplit t x y-millSplit t u y| ≤ (1/0.038)*|x-u| := by
  rw [millSplit,millSplit,add_sub_add_right_eq_sub]
  exact millSpare_lip _ _ _

theorem mill_jump_pos {a b v : ℝ} (h : 0 ≤ a+b) (hv : 0 ≤ v) :
    |millRamp 0.038 a+millRamp 0.038 b-2*oddGaussianTail v| ≤ 2 := by
  have hm := millRamp_mono (by norm_num : (0:ℝ) < 0.038) (show -b ≤ a by linarith)
  rw [millRamp_odd] at hm
  have hu (x) := (le_abs_self _).trans (millRamp_bound 0.038 x)
  have ho := oddGaussianTail_nonneg hv
  have hb := (le_abs_self _).trans (oddGaussianTail_bound v)
  exact abs_le.mpr ⟨by linarith,by linarith [hu a,hu b]⟩

theorem mill_jump (t x y v : ℝ) :
    |millSplit t x y-millNext t x y v| ≤ 2+|millSpare t v| := by
  have he : |millRamp 0.038 (x-t)+millRamp 0.038 (y-t)-2*oddGaussianTail (millPair t x y)| ≤ 2 := by
    rcases le_total 0 (x+y-2*t) with hp|hp
    · exact mill_jump_pos (by linarith) (div_nonneg hp (sqrt_nonneg _))
    have hn : 0 ≤ -millPair t x y := neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hp (sqrt_nonneg _))
    have ht := mill_jump_pos (show 0 ≤ -(x-t)+ -(y-t) by linarith) hn
    rw [millRamp_odd,millRamp_odd,oddGaussianTail_odd,abs_le] at ht
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [millSplit_formula,millNext,gainMean,abs_le]
  rw [abs_le] at he
  exact ⟨by linarith [le_abs_self (millSpare t v)],by linarith [neg_le_abs (millSpare t v)]⟩

end
end V8.RealModel
