import V8Math.BoundaryMass

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

abbrev OtherPairs := (ℝ × ℝ) × ℝ
abbrev otherLaw (P Q R : Measure ℝ) := (P.prod Q).prod R

def shiftedGroup (t : ℝ) (p : Group3) :=
  groupT (p.1-√2*t,p.2.1-√2*t,p.2.2-√2*t)

def placePair (last : Bool) (u v w : ℝ) : Group3 :=
  if last then (v,w,u) else (u,v,w)

def moveT (last : Bool) (t x : ℝ) (p : OtherPairs) :=
  shiftedGroup t (placePair last (rawPair (x,p.1.1)) p.1.2 p.2)

theorem shiftedGroup_meas (t : ℝ) : Measurable (shiftedGroup t) :=
  groupT_meas.comp (show Measurable (fun p : Group3 =>
    (p.1-√2*t,p.2.1-√2*t,p.2.2-√2*t)) by fun_prop)

theorem moveT_joint (last : Bool) (t : ℝ) :
    Measurable (Function.uncurry (moveT last t)) := by
  have hm := shiftedGroup_meas t
  have hn := rawPair_meas
  unfold Function.uncurry moveT placePair
  cases last <;> simp <;> fun_prop

theorem moveT_meas (last : Bool) (t x : ℝ) : Measurable (moveT last t x) := by
  simpa only [Function.comp_def,Function.uncurry_apply_pair] using (moveT_joint last t).comp
    (show Measurable (fun p : OtherPairs => (x,p)) by fun_prop)

theorem two_div_root : (2:ℝ)/√2 = √2 := by
  rw [div_eq_iff (by positivity),← sq,Real.sq_sqrt (by norm_num)]

theorem moveT_gate (t x : ℝ) (p : OtherPairs) :
    moveT false t x p = gatedScore (√2*p.1.2-2*t) (p.2-√2*t) (threeTotal t p.1+x) := by
  rw [← score_raw]
  have h1 : (threeTotal t p.1+x-(√2*p.1.2-2*t))/√2 = rawPair (x,p.1.1)-√2*t := by
    simp only [threeTotal,rawPair]
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
    ring
  have h2 : (√2*p.1.2-2*t)/√2 = p.1.2-√2*t := by
    field_simp
    linear_combination t*Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [h1,h2]
  rfl

theorem moveT_first (t x : ℝ) (p : OtherPairs) :
    |moveT false t x p-moveT false t 0 p| ≤
      capBiasUnit*|x| + crossingNumber t x p.1*jumpFirst (p.2-√2*t) := by
  rw [moveT_gate,moveT_gate,add_zero,mul_comm (crossingNumber _ _ _)]
  exact gatedScore_first _ _ _ _

theorem moveT_second (t x : ℝ) (p : OtherPairs) :
    |moveT false t x p^2-moveT false t 0 p^2| ≤
      (capBiasUnit^2*x^2+(2*capBiasUnit^2*|x|) * |threeTotal t p.1| +
      (2*capBiasUnit*|x|) * |spareValue t p.2|) +
        crossingNumber t x p.1*jumpSecond (p.2-√2*t) := by
  rw [moveT_gate,moveT_gate,add_zero]
  apply (gatedScore_second _ _ _ _).trans
  unfold crossingNumber spareValue pathBill
  exact le_of_eq (by
    have hs := sq_abs x
    linear_combination capBiasUnit^2*hs)

theorem spare_report_lip (t x w : ℝ) :
    |spareValue t (rawPair (x,w))-spareValue t (rawPair (0,w))| ≤ capBiasUnit*|x| := by
  apply (twoScore_lip _ _).trans
  simp only [rawPair,sub_sub_sub_cancel_right,zero_add,← sub_div,add_sub_cancel_right]
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<√2)]
  exact le_of_eq (by field_simp)

theorem moveT_last_first (t x : ℝ) (p : OtherPairs) :
    |moveT true t x p-moveT true t 0 p| ≤ capBiasUnit*|x| := by
  have h := spare_report_lip t x p.1.1
  unfold spareValue at h
  have hp := biasUnit_pos
  simp only [moveT,placePair,ite_true,shiftedGroup,groupT,groupU]
  split
  · rw [add_sub_add_left_eq_sub]
    exact h
  · rw [sub_self,abs_zero]
    positivity

theorem spare_zero_size (t w : ℝ) :
    |spareValue t (rawPair (0,w))| ≤ capBiasUnit*(|w|+2*|t|) := by
  apply (capTwo_abs _).trans
  simp only [rawPair,zero_add]
  apply (mul_le_mul_of_nonneg_left (abs_sub _ _) (mul_nonneg biasUnit_pos.le (Real.sqrt_nonneg _))).trans
  rw [abs_div,abs_mul,abs_of_pos (by positivity : (0:ℝ)<√2)]
  exact le_of_eq (by
    rw [mul_assoc,mul_add,mul_div_cancel₀ _ (by positivity),← mul_assoc (√2:ℝ),
      ← sq,Real.sq_sqrt (by norm_num)])

end
end V8.RealModel
