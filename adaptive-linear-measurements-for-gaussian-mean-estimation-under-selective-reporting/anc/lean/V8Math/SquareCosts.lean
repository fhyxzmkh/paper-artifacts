import V8Math.JumpCosts

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem biasUnit_upper : capBiasUnit ≤ 0.798 := by
  nlinarith [biasUnit_bounds.2.1]

theorem mainSquare_numeric (x : ℝ) :
    capBiasUnit^2*x^2 + (2*capBiasUnit^2*|x|)*2.1 + (2*capBiasUnit*|x|)*0.29 +
      2*0.238*|x| * (capBiasUnit^2+(capBiasUnit+0.29)^2) ≤ 0.64*x^2+6.4*|x| := by
  have h1 := mul_le_mul_of_nonneg_right biasUnit_bounds.2.1 (sq_nonneg x)
  have h2 := mul_le_mul_of_nonneg_right biasUnit_bounds.2.1 (abs_nonneg x)
  have h3 := mul_le_mul_of_nonneg_right biasUnit_upper (abs_nonneg x)
  linarith only [h1,h2,h3,sq_nonneg x,abs_nonneg x]

variable {P Q R : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R] {t : ℝ}

theorem mainSquare_cost (hp : DensityCeiling P standardG 1.01)
    (hq : DensityCeiling Q standardG (1.01^2)) (hr : DensityCeiling R standardG (1.01^2))
    (ht : |t| ≤ 0.021) (x : ℝ) :
    |(∫ p, moveT false t x p^2 ∂otherLaw P Q R) -
      (∫ p, moveT false t 0 p^2 ∂otherLaw P Q R)| ≤ 0.64*x^2+6.4*|x| := by
  let S := otherLaw P Q R
  let b := 2*capBiasUnit^2*|x|
  let c := 2*capBiasUnit*|x|
  have hb : 0 ≤ b := by unfold b; positivity
  have hc : 0 ≤ c := by unfold c;have h := biasUnit_pos;positivity
  have h1 : Integrable (fun p => |threeTotal t p.1|) S :=
    measurePreserving_fst.integrable_comp_of_integrable
      ((threeTotal_lp hp hq t).integrable (by norm_num)).abs
  have h2 : Integrable (fun p => |spareValue t p.2|) S :=
    measurePreserving_snd.integrable_comp_of_integrable
      ((spare_norm hr ht).lp.integrable (by norm_num)).abs
  have h3 : Integrable (fun p => capBiasUnit^2*x^2+b*|threeTotal t p.1|) S :=
    (integrable_const _).add (h1.const_mul _)
  have h4 : Integrable (fun p => capBiasUnit^2*x^2+b*|threeTotal t p.1|+c*|spareValue t p.2|) S :=
    h3.add (h2.const_mul _)
  have h5 := (crossingNumber_int (P := P) (Q := Q) t x).mul_prod (jumpSecond_int hr ht)
  have h6 := expectation_variation (moveT_lp hp hq hr false t x).integrable_sq
    (moveT_lp hp hq hr false t 0).integrable_sq (h4.add h5) (moveT_second t x)
  simp only [Pi.add_apply] at h6
  apply h6.trans
  rw [integral_add h4 h5,integral_add h3 (h2.const_mul _),
    integral_add (integrable_const _) (h1.const_mul _),integral_const,probReal_univ,one_smul,
    integral_const_mul,integral_const_mul,integral_fun_fst (fun p => |threeTotal t p|),
    integral_fun_snd (fun z => |spareValue t z|)]
  simp only [probReal_univ,one_smul]
  exact (add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (threeTotal_abs_mean hp hq ht) hb))
    (mul_le_mul_of_nonneg_left (spare_norm hr ht).abs_mean hc))
    (jumpSecond_mass hp hq hr ht x)).trans (mainSquare_numeric x)

theorem spareSquare_cost (hp : DensityCeiling P standardG 1.01)
    (hq : DensityCeiling Q standardG (1.01^2)) (hr : DensityCeiling R standardG (1.01^2))
    (ht : |t| ≤ 0.021) (x : ℝ) :
    |(∫ p, moveT true t x p^2 ∂otherLaw P Q R) -
      (∫ p, moveT true t 0 p^2 ∂otherLaw P Q R)| ≤ 0.64*x^2+6.4*|x| := by
  have hi : Integrable (fun p => |p.1.1|) (otherLaw P Q R) :=
    measurePreserving_fst.integrable_comp_of_integrable
      ((measurePreserving_fst (ν := Q)).integrable_comp_of_integrable
        (hp.int std_fourLp.integrable.abs))
  have hj : Integrable (fun p => 1+(|p.1.1|+2*|t|)) (otherLaw P Q R) :=
    (integrable_const _).add (hi.add (integrable_const _))
  have hk := expectation_variation (moveT_lp hp hq hr true t x).integrable_sq
    (moveT_lp hp hq hr true t 0).integrable_sq ((integrable_const _).add
      (hj.const_mul (2*capBiasUnit^2*|x|))) (moveT_last_second t x)
  simp only [Pi.add_apply] at hk
  apply hk.trans
  have hm : Integrable (fun p => |p.1.1|+2*|t|) (otherLaw P Q R) := hi.add (integrable_const _)
  rw [integral_add (integrable_const _) (hj.const_mul _),integral_const,probReal_univ,one_smul,
    integral_const_mul,integral_add (integrable_const _) hm,integral_add hi (integrable_const _),
    integral_fun_fst (fun p : ℝ × ℝ => |p.1|),integral_fun_fst (fun x : ℝ => |x|)]
  simp only [integral_const,probReal_univ,one_smul]
  have hu : 1+((∫ x, |x| ∂P)+2*|t|) ≤ 2 :=
    by linarith only [ceiling_abs_mean hp,biasUnit_upper,ht]
  have hl := mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left biasUnit_bounds.2.1 (by norm_num : (0:ℝ) ≤ 2)) (abs_nonneg x))
      hu (by have h := integral_nonneg (μ := P) (fun x : ℝ => abs_nonneg x); positivity)
        (by positivity)
  linarith only [hl,mul_le_mul_of_nonneg_right biasUnit_bounds.2.1 (sq_nonneg x),
    sq_nonneg x,abs_nonneg x]

end
end V8.RealModel
