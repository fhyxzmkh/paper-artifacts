import Paper.GaussianFirstCertificate

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Paper

open MeasureTheory ProbabilityTheory Set Polynomial
open scoped Polynomial NNReal

noncomputable def gaussianCubicPolynomial (a b d : ℝ) : ℝ[X] :=
  (X-C a)*(X-C b)*(X-C d)

noncomputable def gaussianCubicMass (R a b d : ℝ) : ℝ :=
  1+(R-1)*(gaussianSurvival a-gaussianSurvival b+gaussianSurvival d)

noncomputable def gaussianCubicMoment (R a b d : ℝ) (j : ℕ) : ℝ :=
  (R-1)*(standardGaussianDensity a*(realHermitePolynomial j).eval a
    -standardGaussianDensity b*(realHermitePolynomial j).eval b
    +standardGaussianDensity d*(realHermitePolynomial j).eval d)

noncomputable def gaussianCubicShift (a b d m : ℝ) : ℝ :=
  (m-a)*(m-b)*(m-d)+((m-a)+(m-b)+(m-d))

noncomputable def gaussianCubicDerivativeFloor (a b d : ℝ) : ℝ :=
  3+a*b+b*d+d*a-(a+b+d)^2/3

theorem gaussianCubicPolynomial_natDegree_le (a b d : ℝ) :
    (gaussianCubicPolynomial a b d).natDegree ≤ 3 := by
  have h (r : ℝ) : (X-C r : ℝ[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simp)
  unfold gaussianCubicPolynomial
  exact natDegree_mul_le.trans ((add_le_add (natDegree_mul_le.trans (add_le_add (h a) (h b))) (h d)).trans
    (by decide : 1+1+1 ≤ 3))

private theorem gaussianThresholdWeight_cubic_eq_ae (R : ℝ) {a b d : ℝ}
    (hab : a < b) (hbd : b < d) :
    gaussianThresholdWeight R (gaussianCubicPolynomial a b d) =ᵐ[standardGaussian]
      fun x => 1+(R-1)*((Ioi a).indicator (fun _ => (1 : ℝ)) x
        -(Ioi b).indicator (fun _ => (1 : ℝ)) x+(Ioi d).indicator (fun _ => (1 : ℝ)) x) := by
  have hAE : ∀ᵐ x ∂standardGaussian, x ≠ b := by
    rw [ae_iff]
    apply gaussianReal_absolutelyContinuous 0 (by norm_num : (1 : ℝ≥0) ≠ 0)
    have he : {x : ℝ | ¬x ≠ b} = {b} := by ext x; simp
    rw [he,measure_singleton]
  filter_upwards [hAE] with x hxb
  simp only [gaussianThresholdWeight,gaussianCubicPolynomial,eval_mul,eval_sub,eval_X,eval_C]
  by_cases ha : x ≤ a
  · have hb := ha.trans hab.le
    have hd := hb.trans hbd.le
    have hn : (x-a)*(x-b)*(x-d) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ha) (sub_nonpos.mpr hb)) (sub_nonpos.mpr hd)
    rw [ite_eq_right hn.not_gt,Set.indicator_of_notMem (show x ∉ Ioi a from ha.not_gt),
      Set.indicator_of_notMem (show x ∉ Ioi b from hb.not_gt),Set.indicator_of_notMem (show x ∉ Ioi d from hd.not_gt)]
    ring
  · have ha' : a < x := lt_of_not_ge ha
    by_cases hb : x ≤ b
    · have hb' : x < b := lt_of_le_of_ne hb hxb
      have hd := hb'.trans hbd
      have hp : 0 < (x-a)*(x-b)*(x-d) := mul_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg (sub_pos.mpr ha') (sub_neg.mpr hb')) (sub_neg.mpr hd)
      rw [ite_eq_left hp,Set.indicator_of_mem (show x ∈ Ioi a from ha'),
        Set.indicator_of_notMem (show x ∉ Ioi b from hb.not_gt),Set.indicator_of_notMem (show x ∉ Ioi d from hd.not_gt)]
      ring
    · have hb' : b < x := lt_of_not_ge hb
      by_cases hd : x ≤ d
      · have hn : (x-a)*(x-b)*(x-d) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (sub_nonneg.mpr ha'.le) (sub_nonneg.mpr hb'.le)) (sub_nonpos.mpr hd)
        rw [ite_eq_right hn.not_gt,Set.indicator_of_mem (show x ∈ Ioi a from ha'),
          Set.indicator_of_mem (show x ∈ Ioi b from hb'),Set.indicator_of_notMem (show x ∉ Ioi d from hd.not_gt)]
        ring
      · have hd' : d < x := lt_of_not_ge hd
        have hp : 0 < (x-a)*(x-b)*(x-d) :=
          mul_pos (mul_pos (sub_pos.mpr ha') (sub_pos.mpr hb')) (sub_pos.mpr hd')
        rw [ite_eq_left hp,Set.indicator_of_mem (show x ∈ Ioi a from ha'),
          Set.indicator_of_mem (show x ∈ Ioi b from hb'),Set.indicator_of_mem (show x ∈ Ioi d from hd')]
        ring

theorem integral_gaussianThresholdWeight_cubic (R : ℝ) {a b d : ℝ} (hab : a < b) (hbd : b < d)
    (p : ℝ[X]) :
    (∫ x, p.eval x*gaussianThresholdWeight R (gaussianCubicPolynomial a b d) x ∂standardGaussian) =
      (∫ x, p.eval x ∂standardGaussian)+(R-1)*((∫ x in Ioi a, p.eval x ∂standardGaussian)
        -(∫ x in Ioi b, p.eval x ∂standardGaussian)+(∫ x in Ioi d, p.eval x ∂standardGaussian)) := by
  classical
  let g (r : ℝ) := (Ioi r).indicator fun x => p.eval x
  have hg (r : ℝ) : Integrable (g r) standardGaussian :=
    (polynomialEval_integrable_gaussian p 0 1).indicator measurableSet_Ioi
  have he : (fun x => p.eval x*gaussianThresholdWeight R (gaussianCubicPolynomial a b d) x) =ᵐ[standardGaussian]
      fun x => p.eval x+(R-1)*(g a x-g b x+g d x) := by
    filter_upwards [gaussianThresholdWeight_cubic_eq_ae R hab hbd] with x hx
    have hI (r : ℝ) : p.eval x*(Ioi r).indicator (fun _ => (1 : ℝ)) x = g r x := by
      by_cases hxr : x ∈ Ioi r <;> simp [g,hxr]
    rw [hx]
    calc
      _ = p.eval x+(R-1)*(p.eval x*(Ioi a).indicator (fun _ => (1 : ℝ)) x
        -p.eval x*(Ioi b).indicator (fun _ => (1 : ℝ)) x
        +p.eval x*(Ioi d).indicator (fun _ => (1 : ℝ)) x) := by ring
      _ = _ := by rw [hI,hI,hI]
  have hleft : Integrable (fun x => g a x-g b x) standardGaussian := (hg a).sub (hg b)
  have hsum : Integrable (fun x => g a x-g b x+g d x) standardGaussian := hleft.add (hg d)
  rw [integral_congr_ae he,integral_add (polynomialEval_integrable_gaussian p 0 1)
    (hsum.const_mul (R-1)),integral_const_mul,integral_add hleft (hg d),integral_sub (hg a) (hg b)]
  simp only [g,integral_indicator measurableSet_Ioi]

theorem gaussianThresholdWeight_cubic_mass (R : ℝ) {a b d : ℝ} (hab : a < b) (hbd : b < d) :
    (∫ x, gaussianThresholdWeight R (gaussianCubicPolynomial a b d) x ∂standardGaussian) =
      gaussianCubicMass R a b d := by
  simpa only [eval_one,one_mul,integral_const,Measure.real_def,measure_univ,ENNReal.toReal_one,one_smul,
    gaussianCubicMass,gaussianSurvival] using integral_gaussianThresholdWeight_cubic R hab hbd 1

theorem gaussianThresholdWeight_cubic_moment (R : ℝ) {a b d : ℝ} (hab : a < b) (hbd : b < d) (j : ℕ) :
    (∫ x, (realHermitePolynomial (j+1)).eval x*gaussianThresholdWeight R (gaussianCubicPolynomial a b d) x
       ∂standardGaussian) = gaussianCubicMoment R a b d j := by
  rw [integral_gaussianThresholdWeight_cubic R hab hbd,
    ← gaussianShiftPolynomialFunctional_apply 0,gaussianShiftPolynomialFunctional_hermite,
    zero_pow (by omega : j+1 ≠ 0),zero_add]
  simp only [integral_realHermitePolynomial_succ_Ioi,gaussianCubicMoment]

theorem gaussianShiftPolynomialFunctional_cubic (a b d m : ℝ) :
    gaussianShiftPolynomialFunctional m (gaussianCubicPolynomial a b d) = gaussianCubicShift a b d m := by
  have hP : gaussianCubicPolynomial a b d = realHermitePolynomial 3-
      (a+b+d) • realHermitePolynomial 2+(a*b+b*d+d*a+3) • realHermitePolynomial 1-
      (a*b*d+(a+b+d)) • realHermitePolynomial 0 := by
    simp only [gaussianCubicPolynomial,realHermitePolynomial_zero,realHermitePolynomial_one,
      realHermitePolynomial_two,realHermitePolynomial_three,Polynomial.smul_eq_C_mul,map_add,map_mul,mul_one]
    ring
  rw [hP]
  simp only [map_sub,map_add,map_smul,gaussianShiftPolynomialFunctional_hermite,smul_eq_mul,pow_one,pow_zero,
    gaussianCubicShift]
  ring

theorem strictMono_gaussianCubicShift {a b d : ℝ} (hfloor : 0 < gaussianCubicDerivativeFloor a b d) :
    StrictMono (gaussianCubicShift a b d) := by
  intro x y hxy
  have he : gaussianCubicShift a b d y-gaussianCubicShift a b d x =
      (y-x)*(3/4*(x+y-2*(a+b+d)/3)^2+(y-x)^2/4+gaussianCubicDerivativeFloor a b d) := by
    unfold gaussianCubicShift gaussianCubicDerivativeFloor
    ring
  rw [← sub_pos,he]
  exact mul_pos (sub_pos.mpr hxy) (by positivity)

/-- Ordered cubic roots and the four frozen equations certify the
third-order optimum when the shifted expectation is globally increasing. -/
theorem gaussianMomentCapacity_three_of_root {R a b d m : ℝ} (hR : 1 < R)
    (hab : a < b) (hbd : b < d) (hm : 0 ≤ m)
    (hMom : ∀ j : Fin 3, gaussianCubicMoment R a b d j.val =
      m^(j.val+1)*gaussianCubicMass R a b d)
    (hShift : gaussianCubicShift a b d m = 0)
    (hfloor : 0 < gaussianCubicDerivativeFloor a b d) :
    gaussianMomentCapacity 3 R = m := by
  apply gaussianMomentCapacity_eq_of_threshold_certificate (by decide : 0 < 3) hR hm
    (gaussianCubicPolynomial a b d) (gaussianCubicPolynomial_natDegree_le a b d)
  · intro j
    apply (div_eq_iff (gaussianThresholdWeight_integral_pos hR.le _).ne').mpr
    rw [gaussianThresholdWeight_cubic_moment R hab hbd,
      gaussianThresholdWeight_cubic_mass R hab hbd]
    exact hMom j
  · rw [gaussianShiftPolynomialFunctional_cubic,hShift]
  · intro z hz
    rw [gaussianShiftPolynomialFunctional_cubic,← hShift]
    exact strictMono_gaussianCubicShift hfloor hz

end Paper

