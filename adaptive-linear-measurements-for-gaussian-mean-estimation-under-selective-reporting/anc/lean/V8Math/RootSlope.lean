import V8Math.BitCommonEvent

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace PrivateBit

theorem reciprocal_exp {v : ℝ} (hv : 0 < v) : 1/v-1/2 ≤ 1/(Real.exp v-1) := by
  let F (x : ℝ) := (x-2)*Real.exp x+x+2
  have hd (x : ℝ) : HasDerivAt F ((x-1)*Real.exp x+1) x := by
    unfold F
    convert ((((hasDerivAt_id' x).sub_const 2).mul (Real.hasDerivAt_exp x)).add
      (hasDerivAt_id' x)).add_const 2 using 1
    ring
  have hm : Monotone F := by
    apply monotone_of_hasDerivAt_nonneg hd
    intro x
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
    change (0:ℝ) ≤ (x-1)*Real.exp x+1
    linarith
  have hh := hm hv.le
  simp only [F,Real.exp_zero] at hh
  have he : 0 < Real.exp v - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hv)
  field_simp
  linarith

theorem reciprocal_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    4/(a+b) ≤ 1/a+1/b := by
  field_simp
  nlinarith [sq_nonneg (a-b)]

theorem crossed_slope {r s z : ℝ} (hr : 1.88 < r) (hs : s < 4.08)
    (hz : z ∈ Ioo r s) :
    0 < -1.251 + 0.41/(Real.exp (0.41*(z-r))-1) +
      0.339/(Real.exp (0.339*(s-z))-1) := by
  have hd : 0 < z-r := sub_pos.mpr hz.1
  have he : 0 < s-z := sub_pos.mpr hz.2
  have h {v t : ℝ} (hv : 0 < v) (ht : 0 < t) :
      1/t-v/2 ≤ v/(Real.exp (v*t)-1) := by
    have hi := mul_le_mul_of_nonneg_left (reciprocal_exp (mul_pos hv ht)) hv.le
    rw [mul_sub,mul_one_div,mul_one_div,mul_one_div,show v/(v*t) = 1/t by field_simp] at hi
    exact hi
  have h₁ := h (show (0:ℝ) < 0.41 by norm_num) hd
  have h₂ := h (show (0:ℝ) < 0.339 by norm_num) he
  have h₃ := reciprocal_pair hd he
  have h₄ : 1.7 < 4/(z-r+(s-z)) := (lt_div_iff₀ (add_pos hd he)).mpr (by linarith)
  linarith

end PrivateBit

end
end V8.RealModel
