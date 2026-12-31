import V8Math.RareSmall

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem Encoder.gaussian_test (f : Encoder) {x y : ℝ} (hxy : x ≤ y) (t : ℝ) :
    f.meanBit y-shiftRatio x y t*f.meanBit x ≤ Q (t-y)-shiftRatio x y t*Q (t-x) := by
  obtain ⟨hi,he⟩ := f.chance_integral (gaussianReal y 1)
  obtain ⟨hj,hf⟩ := f.chance_integral (gaussianReal x 1)
  have hh := integral_mono (hi.sub (hj.const_mul (shiftRatio x y t)))
    (integrable_const (Q (t-y)-shiftRatio x y t*Q (t-x)))
    (fun z => V8.RealModel.gaussian_test hxy t (f.level_meas z))
  simp only [Pi.sub_apply] at hh
  rw [integral_sub hi (hj.const_mul _),integral_const_mul,he,hf,
    integral_const,probReal_univ,one_smul] at hh
  exact hh

theorem tail_ratio_bound (t : ℝ) {x y : ℝ} (hxy : x < y) :
    Q (t-y) ≤ Real.exp ((y-x)*H (t-x))*Q (t-x) := by
  obtain ⟨z,hz,h⟩ := exists_hasDerivAt_eq_slope (f := score t) (fun v => H (t-v)) hxy
    (fun v _ => (score_deriv t v).continuousAt.continuousWithinAt) (fun v _ => score_deriv t v)
  have hh := H_mono (sub_le_sub (le_refl t) hz.1.le)
  rw [h,div_le_iff₀ (sub_pos.mpr hxy),mul_comm] at hh
  have he := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp hh)
  rw [score,score,Real.exp_add,Real.exp_log (Q_pos _),Real.exp_log (Q_pos _)] at he
  exact he

theorem Encoder.tail_growth (f : Encoder) {x y : ℝ} (hxy : x < y) {z : ℝ}
    (hp : Q z ≤ f.meanBit x) :
    f.meanBit y ≤ Real.exp ((y-x)*H z)*f.meanBit x := by
  let t := z+x
  have ht : t-x = z := add_sub_cancel_right _ _
  have hr := V8.RealModel.gaussian_test hxy.le t MeasurableSet.empty
  simp only [eventProb,measureReal_empty,mul_zero,sub_zero,ht] at hr
  have he := tail_ratio_bound t hxy
  rw [ht] at he
  have hh := f.gaussian_test hxy.le t
  rw [ht] at hh
  have hb : shiftRatio x y t ≤ Real.exp ((y-x)*H z) :=
    le_of_mul_le_mul_right ((sub_nonneg.mp hr).trans he) (Q_pos z)
  linarith only [hh,he,mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hp)]

theorem strict_growth_cap {x y B L z : ℝ} {f : Encoder}
    (hL : 0 < L) (hxy : x < y) (hs : (y-x)*B = Real.log 3)
    (hh : H z ≤ B-1/L) (hp : Q z ≤ f.meanBit x) (hd : 1/L ≤ y-x)
    (hu : y-x ≤ L) : f.meanBit y ≤ (3-1/L^2)*f.meanBit x := by
  have hs' : 0 ≤ (y-x)/L := div_nonneg (sub_nonneg.mpr hxy.le) hL.le
  have hk : (y-x)/L ≤ 1 := (div_le_one hL).mpr hu
  have he := (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hxy.le))
  rw [mul_sub,hs,mul_one_div] at he
  have hb := Real.exp_le_exp.mpr he
  rw [Real.exp_sub,Real.exp_log (by norm_num)] at hb
  have hlo : 1/L^2 ≤ (y-x)/L := by
    rw [sq,div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right hd hL.le
  have h₁ : 3/Real.exp ((y-x)/L) ≤ 3-1/L^2 := by
    apply le_trans (div_le_div_of_nonneg_left (by norm_num)
      (show 0 < (y-x)/L+1 by linarith) (Real.add_one_le_exp _))
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hlo (show 0 ≤ (y-x)/L+1 by linarith)]
  exact (f.tail_growth hxy hp).trans (mul_le_mul_of_nonneg_right (hb.trans h₁)
    ((Q_pos _).le.trans hp))

end
end V8.RealModel
