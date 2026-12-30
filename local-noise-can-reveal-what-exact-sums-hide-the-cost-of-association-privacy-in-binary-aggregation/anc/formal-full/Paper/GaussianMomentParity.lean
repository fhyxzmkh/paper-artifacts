import Paper.GaussianThresholdMomentGap
import Paper.GaussianThresholdStein
import Paper.GaussianInteriorSmoothing

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace Paper

open MeasureTheory ProbabilityTheory Set Polynomial
open scoped BigOperators Polynomial

private theorem linearMap_eq_next_hermite_of_good_top
    (L₁ L₂ : ℝ[X] →ₗ[ℝ] ℝ) {k : ℕ}
    (h : ∀ j : ℕ, j ≤ k → L₁ (realHermitePolynomial j) = L₂ (realHermitePolynomial j))
    {p : ℝ[X]} (hp : p.natDegree ≤ k+1) (hpc : p.coeff (k+1) ≠ 0)
    (he : L₁ p = L₂ p) : L₁ (realHermitePolynomial (k+1)) = L₂ (realHermitePolynomial (k+1)) := by
  let a := p.coeff (k+1)
  let q := p-a • realHermitePolynomial (k+1)
  have hq₁ : q.natDegree ≤ k+1 := by
    unfold q
    refine (natDegree_sub_le _ _).trans (max_le hp ?_)
    exact (natDegree_smul_le _ _).trans (le_of_eq (realHermitePolynomial_natDegree _))
  have hq₀ : q.coeff (k+1) = 0 := by
    unfold q
    rw [coeff_sub,Polynomial.smul_eq_C_mul,coeff_C_mul,realHermitePolynomial_coeff_degree,mul_one]
    exact sub_self _
  have hq : q.natDegree ≤ k := by
    by_contra! hn
    have hdeg : q.natDegree = k+1 := le_antisymm hq₁ hn
    have hne : q ≠ 0 := by
      intro h
      simp [h] at hn
    exact (leadingCoeff_ne_zero.mpr hne) (by rw [leadingCoeff,hdeg,hq₀])
  have hL := linearMap_eq_of_eq_hermite L₁ L₂ k h q hq
  have hsum : q+a • realHermitePolynomial (k+1) = p := sub_add_cancel _ _
  have he' : L₁ (q+a • realHermitePolynomial (k+1)) = L₂ (q+a • realHermitePolynomial (k+1)) := by
    simpa only [hsum] using he
  simp only [map_add,hL,map_smul,smul_eq_mul] at he'
  exact mul_left_cancel₀ hpc (add_left_cancel he')

theorem gaussianMomentCapacity_antitone {j k : ℕ} (hj : 0 < j) (hjk : j ≤ k) {R : ℝ} (hR : 1 < R) :
    gaussianMomentCapacity k R ≤ gaussianMomentCapacity j R := by
  let m := gaussianMomentCapacity k R
  have hgreat := (gaussianMomentCapacity_pos_and_isGreatest (hj.trans_le hjk) hR).2
  obtain ⟨w,hw,hb,hm⟩ := (mem_gaussianMomentBody_iff hR.le (hermiteMomentCurve k m)).mp hgreat.1.2
  apply (gaussianMomentCapacity_pos_and_isGreatest hj hR).2.2
  refine ⟨hgreat.1.1,?_⟩
  apply (mem_gaussianMomentBody_iff hR.le _).mpr
  exact ⟨w,hw,hb,fun i => hm (Fin.castLE hjk i)⟩

private theorem threshold_hermite_match_of_vector {R m : ℝ} (hR : 1 ≤ R) (A : ℝ[X]) {k : ℕ}
    (hMom : ∀ j : Fin k,
      (∫ x, (realHermitePolynomial (j.val+1)).eval x*gaussianThresholdWeight R A x ∂standardGaussian) /
        (∫ x, gaussianThresholdWeight R A x ∂standardGaussian) = m^(j.val+1)) :
    ∀ j : ℕ, j ≤ k → thresholdPolynomialFunctional hR A (realHermitePolynomial j) =
      gaussianShiftPolynomialFunctional m (realHermitePolynomial j) := by
  intro j hj
  rw [thresholdPolynomialFunctional,weightedPolynomialFunctional_apply,gaussianShiftPolynomialFunctional_apply]
  simp only [← hermiteEval_eq_realHermitePolynomial,integral_hermiteEval_gaussian_shift]
  by_cases hz : j = 0
  · subst j
    simp [hermiteEval,Polynomial.hermite_zero,div_self (gaussianThresholdWeight_integral_pos hR A).ne']
  · let i : Fin k := ⟨j-1,by omega⟩
    have hi : i.val+1 = j := by dsimp [i]; omega
    have hh := hMom i
    simpa only [hi,← hermiteEval_eq_realHermitePolynomial] using hh

/-- The adjacent-order Gaussian price identity and strict next-order drop for
every positive odd order. -/
theorem gaussianMomentCapacity_adjacent_orders {k : ℕ} (hk : Odd k) {R : ℝ} (hR : 1 < R) :
    gaussianMomentCapacity k R = gaussianMomentCapacity (k+1) R ∧
      gaussianMomentCapacity (k+2) R < gaussianMomentCapacity k R := by
  have hk₀ : 0 < k := hk.pos
  let m := gaussianMomentCapacity k R
  have hM := gaussianMomentCapacity_pos_and_isGreatest hk₀ hR
  obtain ⟨A,hAn,hdA,hA0,hMom,hUnique⟩ := exists_gaussianThreshold_of_greatest hR.le hM.2
  let w := gaussianThresholdWeight R A
  let Lw := thresholdPolynomialFunctional hR.le A
  let Lm := gaussianShiftPolynomialFunctional m
  have hLow : ∀ j : ℕ, j ≤ k → Lw (realHermitePolynomial j) = Lm (realHermitePolynomial j) :=
    threshold_hermite_match_of_vector hR.le A hMom
  have hPoly := linearMap_eq_of_eq_hermite Lw Lm k hLow
  obtain ⟨J,hCard,hOdd,hGap⟩ := gaussianThresholdDifference_moment_gap hR.le hM.1 hAn
  have hCardLower : k < J.card := by
    by_contra! hc
    have he := hPoly (cutSetPolynomial J) ((cutSetPolynomial_natDegree_le J).trans hc)
    exact hGap.not_ge he.le
  have hCardEq : J.card = k+2 := by
    obtain ⟨u,hu⟩ := hk
    obtain ⟨v,hv⟩ := hOdd
    omega
  have hdAeq : A.natDegree = k := by omega
  let p : ℝ[X] := X*A-A.derivative
  have hder : A.derivative.natDegree ≤ k :=
    (natDegree_derivative_le A).trans ((Nat.sub_le _ _).trans hdA)
  have hp : p.natDegree ≤ k+1 := by
    unfold p
    refine (natDegree_sub_le _ _).trans (max_le ?_ (hder.trans (Nat.le_succ _)))
    exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  have hpc : p.coeff (k+1) ≠ 0 := by
    unfold p
    rw [coeff_sub,coeff_X_mul,coeff_eq_zero_of_natDegree_lt (hder.trans_lt (Nat.lt_succ_self _)),sub_zero]
    rw [← hdAeq,← leadingCoeff]
    exact leadingCoeff_ne_zero.mpr hAn
  have hwP : Lw p = 0 := by
    have hh := integral_gaussianThresholdWeight_stein A hAn hR.le 0
    unfold Lw thresholdPolynomialFunctional
    rw [weightedPolynomialFunctional_apply]
    simp only [p,eval_sub,eval_mul,eval_X]
    simp only [sub_zero] at hh
    rw [hh,zero_div]
  have hShiftP : Lm (p-C m*A) = 0 := by
    have hh := integral_gaussianThresholdWeight_stein A hAn (R := 1) le_rfl m
    rw [gaussianShiftPolynomialFunctional_apply]
    simp only [gaussianThresholdWeight,ite_self,mul_one] at hh
    rw [← hh]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [p,eval_sub,eval_mul,eval_X,eval_C]
    ring
  have hShiftA : Lm A = 0 := by
    rw [← hPoly A hdA]
    change thresholdPolynomialFunctional hR.le A A = 0
    rw [thresholdPolynomialFunctional,weightedPolynomialFunctional_apply,hA0,zero_div]
  have hmP : Lm p = 0 := by
    rw [map_sub,← Polynomial.smul_eq_C_mul,map_smul,hShiftA,smul_zero,sub_zero] at hShiftP
    exact hShiftP
  have hNext := linearMap_eq_next_hermite_of_good_top Lw Lm hLow hp hpc (hwP.trans hmP.symm)
  have hLow' (j : ℕ) (hj : j ≤ k+1) : Lw (realHermitePolynomial j) = Lm (realHermitePolynomial j) := by
    by_cases h : j≤k
    · exact hLow j h
    · rwa [show j = k+1 by omega]
  have hmNext : m ∈ momentCurveGains (gaussianMomentBody (k+1) R) := by
    refine ⟨hM.2.1.1,?_⟩
    apply (mem_gaussianMomentBody_iff hR.le _).mpr
    refine ⟨w,measurable_gaussianThresholdWeight R A,gaussianThresholdWeight_bounds hR.le A,?_⟩
    intro j
    have hh := (hLow' (j.val+1) (by omega)).symm
    change gaussianShiftPolynomialFunctional m _ = thresholdPolynomialFunctional hR.le A _ at hh
    rw [gaussianShiftPolynomialFunctional_apply,thresholdPolynomialFunctional,weightedPolynomialFunctional_apply] at hh
    simpa only [hermiteMomentCurve,← hermiteEval_eq_realHermitePolynomial,integral_hermiteEval_gaussian_shift] using hh
  have hNextMax : m ≤ gaussianMomentCapacity (k+1) R :=
    (gaussianMomentCapacity_pos_and_isGreatest (by omega) hR).2.2 hmNext
  refine ⟨le_antisymm hNextMax (gaussianMomentCapacity_antitone hk₀ (by omega) hR),?_⟩
  apply lt_of_le_of_ne (gaussianMomentCapacity_antitone hk₀ (by omega) hR)
  intro hSame
  have hMore := (gaussianMomentCapacity_pos_and_isGreatest (k := k+2) (by omega) hR).2.1.2
  rw [hSame] at hMore
  obtain ⟨v,hv,hb,hV⟩ := (mem_gaussianMomentBody_iff hR.le _).mp hMore
  have hLp : MemLp v 2 standardGaussian :=
    MemLp.of_bound hv.aestronglyMeasurable R (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (hb x).1)]
      exact (hb x).2)
  let vL := hLp.toLp v
  have hVL : vL ∈ l2WeightBox standardGaussian R := hLp.coeFn_toLp.mono fun x hx => by
    change vL x ∈ Icc (1 : ℝ) R
    rw [show vL x = v x from hx]
    exact hb x
  have hCarry : l2MomentVector standardGaussian (fun j : Fin k => gaussianHermiteL2 (j.val+1)) vL =
      hermiteMomentCurve k m := by
    funext i
    rw [l2MomentVector_eq_integrals]
    have he : (fun x => gaussianHermiteL2 (i.val+1) x*vL x) =ᵐ[standardGaussian]
        fun x => (realHermitePolynomial (i.val+1)).eval x*v x := by
      filter_upwards [gaussianHermiteL2_ae (i.val+1),hLp.coeFn_toLp] with x hx hy
      rw [hx,show vL x = v x from hy]
    rw [integral_congr_ae he,integral_congr_ae hLp.coeFn_toLp]
    exact (hV (Fin.castLE (by omega : k ≤ k+2) i)).symm
  have hvw : v =ᵐ[standardGaussian] w := hLp.coeFn_toLp.symm.trans (hUnique vL hVL hCarry)
  have hFull (j : Fin (k+2)) :
      (∫ x, (realHermitePolynomial (j.val+1)).eval x*w x ∂standardGaussian) /
        (∫ x, w x ∂standardGaussian) = m^(j.val+1) := by
    have he := integral_congr_ae (hvw.mono fun x hx => congrArg ((realHermitePolynomial (j.val+1)).eval x * ·) hx)
    rw [← he, ← integral_congr_ae hvw]
    exact (hV j).symm
  have hFullPoly := linearMap_eq_of_eq_hermite Lw Lm (k+2) (threshold_hermite_match_of_vector hR.le A hFull)
  have hSameMom := hFullPoly (cutSetPolynomial J) ((cutSetPolynomial_natDegree_le J).trans hCardEq.le)
  exact hGap.not_ge hSameMom.le

end Paper

