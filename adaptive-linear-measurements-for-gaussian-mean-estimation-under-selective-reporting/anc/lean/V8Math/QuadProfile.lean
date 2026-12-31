import V8Math.QuadWeight

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def quadH : ℝ := √2*0.038
def quadOffset (t : ℝ) := √2*t
def quadProfile (x d : ℝ) := 1+millRamp quadH (x-|d|)

theorem quad_h_range : 0.053 < quadH ∧ quadH < 0.054 := by
  have hl : (1.414:ℝ) ≤ √2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)];norm_num
  have hr : √(2:ℝ) ≤ 1.415 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  unfold quadH;constructor <;> linarith

theorem quad_h_pos : 0 < quadH := lt_trans (by norm_num) quad_h_range.1

theorem quad_offset_small {t : ℝ} (ht : |t| ≤ 0.022) : |quadOffset t| ≤ 0.032 := by
  have hr : √(2:ℝ) ≤ 1.415 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  rw [quadOffset,abs_mul,abs_of_nonneg (by positivity : 0 ≤ √(2:ℝ))]
  exact (mul_le_mul hr ht (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem quad_position {t w : ℝ} (ht : |t| ≤ 0.022) (hg : w-quadOffset t ∈ millGate) :
    quadSide w*(w-quadOffset t) = |w-quadOffset t| ∧
    0 < |w-quadOffset t|-quadH ∧ |w-quadOffset t|-quadH < |w| ∧
    |w| < |w-quadOffset t|+quadH := by
  have hm : 0.127 < |w-quadOffset t| := hg.1
  have hd := quad_offset_small ht
  have hl := quad_h_range
  constructor
  · obtain ⟨hl',hr'⟩ := abs_le.mp hd
    rw [lt_abs] at hm
    rw [quadSide];split
    · rw [one_mul,abs_of_nonneg (by rcases hm with h|h <;> linarith : 0 ≤ w-quadOffset t)]
    rw [neg_one_mul,abs_of_neg (by rcases hm with h|h <;> linarith : w-quadOffset t < 0)]
  refine ⟨by linarith,by linarith [abs_sub w (quadOffset t)],?_⟩
  have he := abs_add_le (w-quadOffset t) (quadOffset t)
  rw [sub_add_cancel] at he; linarith

theorem quad_profile_meas (x : ℝ) : Measurable (quadProfile x) :=
  ((millRamp_meas _).comp (measurable_const.sub continuous_id'.abs.measurable)).const_add _

theorem quad_profile_bound (x d : ℝ) : |quadProfile x d| ≤ 2 := by
  apply (abs_add_le _ _).trans
  rw [abs_one]
  linarith [millRamp_bound quadH (x-|d|)]

theorem quad_profile_first {x d : ℝ} (hd : 0 ≤ d) (h : d ≤ x-quadH) :
    quadProfile x d = 2 := by
  rw [quadProfile,abs_of_nonneg hd,millRamp_high quad_h_pos (by linarith)]
  norm_num

theorem quad_profile_mid {x d : ℝ} (hd : 0 ≤ d) (hl : x-quadH ≤ d) (hr : d ≤ x+quadH) :
    quadProfile x d = (-1/quadH)*d+(x+quadH)/quadH := by
  have hh := quad_h_pos
  rw [quadProfile,abs_of_nonneg hd,millRamp_mid hh (abs_le.mpr ⟨by linarith,by linarith⟩)]
  field_simp;ring

theorem quad_profile_last {x d : ℝ} (hd : 0 ≤ d) (hr : x+quadH ≤ d) :
    quadProfile x d = 0 := by
  have he := millRamp_high quad_h_pos (z := -(x-d)) (by linarith)
  rw [millRamp_odd] at he
  rw [quadProfile,abs_of_nonneg hd]
  linarith

end
end V8.RealModel
