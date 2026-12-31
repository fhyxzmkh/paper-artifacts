import V8Math.CenterTail
import V8Math.GainScalar

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem centerTailCost_raw {u τ : ℝ} (hu : |u| ≤ 0.01) (ht : 0 < τ) :
    centerTailCost u τ ≤ 18*τ^2*(Q (0.99/τ)+(0.99/τ)*phi (0.99/τ)) := by
  let x := 0.99/τ
  have hn : MeasurePreserving (fun z : ℝ => -z) standardG standardG := standardG_neg_preserve
  have hi : Integrable (fun z => halfSquare x (-z)) standardG :=
    hn.integrable_comp_of_integrable (halfSquare_int x)
  have hj : Integrable (fun z => halfSquare x z+halfSquare x (-z)) standardG :=
    (halfSquare_int x).add hi
  apply (integral_mono (centerTail_int u τ) (hj.const_mul _) (centerTail_majorant hu ht)).trans
  rw [integral_const_mul,integral_add (halfSquare_int x) hi,← preserved_integral hn
    (halfSquare_meas x),halfSquare_mean]
  unfold x
  exact le_of_eq (by ring)

theorem centerTailCost_exp {u τ : ℝ} (hu : |u| ≤ 0.01) (ht : 0 < τ) (hb : τ ≤ 0.1) :
    centerTailCost u τ ≤ Real.exp (-(0.49/τ^2)) := by
  let x := 0.99/τ
  have hx : 1 ≤ x := by unfold x;rw [le_div_iff₀ ht];linarith
  have hq : Q x ≤ phi x := (le_mul_of_one_le_left (Q_pos _).le hx).trans (mills _)
  have hp : phi x ≤ 0.4*Real.exp (-(0.49/τ^2)) := by
    have ha : phi 0 ≤ 0.4 := by
      have h : capBiasUnit ≤ 0.8 := by nlinarith [biasUnit_bounds.2.1]
      linarith only [h,capBiasUnit_density]
    have he : -x^2/2 ≤ -(0.49/τ^2) := by unfold x;field_simp;norm_num
    rw [show phi x = phi 0*Real.exp (-x^2/2) by simp [phi_eq]]
    exact mul_le_mul ha (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by norm_num)
  have hr : 18*τ^2*(1+x) ≤ 2.5 := by
    have he : τ^2*x = 0.99*τ := by unfold x;field_simp
    linarith only [he,hb,pow_le_pow_left₀ ht.le hb 2]
  apply (centerTailCost_raw hu ht).trans
  calc
    _ ≤ 18*τ^2*((1+x)*phi x) := mul_le_mul_of_nonneg_left
      (show Q x+x*phi x ≤ _ by linarith only [hq]) (by positivity)
    _ ≤ 2.5*(0.4*Real.exp (-(0.49/τ^2))) := by
      rw [← mul_assoc]
      exact mul_le_mul hr hp (phi_pos _).le (by norm_num)
    _ = _ := by ring

theorem small_prior_numeric {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 0.0001) :
    8*Real.exp (-(1/(5*ε))) ≤ ε^8 := by
  have h := Real.pow_div_factorial_le_exp _ (show 0 ≤ 1/(5*ε) by positivity) 14
  have hc : (14:ℕ).factorial = 87178291200 := by decide
  rw [hc] at h
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity))
  push_cast
  field_simp
  linarith only [pow_le_pow_left₀ he.le hu 6]

theorem centerTailCost_small {ε u : ℝ} (he : 0 < ε) (hh : ε ≤ 0.0001)
    (hu : |u| ≤ 0.01) :
    centerTailCost u (√ε) ≤ 8*Real.exp (-(1/(5*ε))) ∧
    8*Real.exp (-(1/(5*ε))) ≤ ε^8 := by
  refine ⟨?_,small_prior_numeric he hh⟩
  have h := centerTailCost_exp hu (Real.sqrt_pos_of_pos he)
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩)
  rw [Real.sq_sqrt he.le] at h
  apply h.trans
  apply le_trans _ (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num : (1:ℝ) ≤ 8))
  exact Real.exp_le_exp.mpr (by field_simp;norm_num)

end
end V8.RealModel
