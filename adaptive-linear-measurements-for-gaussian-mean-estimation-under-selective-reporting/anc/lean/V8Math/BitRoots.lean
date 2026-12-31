import V8Math.RootSlope

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace PrivateBit

def r (l : ℝ) := -0.795+Real.log (3*l)/0.41
def s := 0.8305+Real.log 3/0.339
def K (l z : ℝ) := gaussianPDFReal (-0.59) 1 z/(2*l)-1.5*gaussianPDFReal (-1) 1 z
def J (z : ℝ) := 1.5*gaussianPDFReal 0.661 1 z-gaussianPDFReal 1 1 z/2

theorem r_low {l : ℝ} (hl : 1 ≤ l) : 1.88 < r l := by
  have he := Real.log_le_log (by norm_num : (0:ℝ) < 3) (show 3 ≤ 3*l by linarith)
  unfold r
  norm_num
  linarith [Real.log_three_gt_d9]

theorem s_range : 4 < s ∧ s < 4.08 := by
  have he : s = root 0.339+1 := by unfold s root;ring
  rw [he]
  exact roots.2.2

set_option maxRecDepth 5000 in
theorem cutoff_exp : 6.5 < Real.exp 1.87575 ∧ Real.exp 1.87575 < 6.6 := by
  have h := expOK_sound 1.87575 6.5 6.6 (by decide +kernel)
  push_cast at h
  exact h

theorem root_small {l : ℝ} (hl : 1 ≤ l) (hr : r l < 3.78) : l < 2.2 := by
  have he : Real.log (3*l) < 1.87575 := by unfold r at hr;norm_num at hr;linarith
  have hh := (Real.exp_lt_exp.mpr he).trans cutoff_exp.2
  rw [Real.exp_log (by linarith)] at hh
  linarith

theorem root_first : r 1.001 < 3.78 := by
  have h := Real.log_lt_log (by norm_num : (0:ℝ)<3*1.001)
    ((show (3:ℝ)*1.001 < 6.5 by norm_num).trans cutoff_exp.1)
  rw [Real.log_exp] at h
  unfold r
  norm_num at h ⊢
  linarith

theorem K_factor {l : ℝ} (hl : 0 < l) (z : ℝ) :
    K l z = (1.5*gaussianPDFReal (-1) 1 z)*(Real.exp (0.41*(z-r l))-1) := by
  have hh : shiftRatio (-1) (-0.59) z = 3*l*Real.exp (0.41*(z-r l)) := by
    rw [shiftRatio,show ((-0.59:ℝ)- -1)*(z-(-1 + -0.59)/2) =
      Real.log (3*l)+0.41*(z-r l) by unfold r;ring,
      Real.exp_add,Real.exp_log (by positivity)]
  rw [K,shift_ratio (-1) (-0.59),hh]
  field_simp
  ring

theorem J_factor (z : ℝ) :
    J z = (gaussianPDFReal 1 1 z/2)*(Real.exp (0.339*(s-z))-1) := by
  have he : 3*shiftRatio 1 0.661 z = Real.exp (0.339*(s-z)) := by
    rw [shiftRatio,show 0.339*(s-z) = Real.log 3 + (0.661-1)*(z-(1+0.661)/2) by
      unfold s;ring,Real.exp_add,Real.exp_log (by norm_num)]
  rw [J,shift_ratio 1 0.661,← he]
  ring

theorem K_pos {l z : ℝ} (hl : 0 < l) : 0 < K l z ↔ r l < z := by
  rw [K_factor hl,mul_pos_iff_of_pos_left
    (mul_pos (by norm_num) (gaussianPDFReal_pos _ _ _ one_ne_zero)),sub_pos,
    Real.one_lt_exp_iff,mul_pos_iff_of_pos_left (by norm_num),sub_pos]

theorem J_pos {z : ℝ} : 0 < J z ↔ z < s := by
  rw [J_factor,div_mul_eq_mul_div,div_pos_iff_of_pos_right (by norm_num),
    mul_pos_iff_of_pos_left (gaussianPDFReal_pos _ _ _ one_ne_zero),sub_pos,
    Real.one_lt_exp_iff,mul_pos_iff_of_pos_left (by norm_num),sub_pos]

end PrivateBit

end
end V8.RealModel
