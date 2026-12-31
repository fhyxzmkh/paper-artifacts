import V8Math.EqualChi

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace EqualGroups

theorem first_two :
    (∫ y, y ∂positive) = 0 ∧ (∫ y, y ∂negative) = 0 ∧
    (∫ y, y^2 ∂positive) = v ∧ (∫ y, y^2 ∂negative) = v := by
  have hz : (∫ y, y ∂positive) = 0 := signSignal_mean (by norm_num)
  have he : (∫ y, y^2 ∂positive) = v := by
    rw [positive,signSignal_second (by norm_num),v,u_eq]
  refine ⟨hz,reflect_center hz,he,?_⟩
  rw [negative,integral_map measurable_neg.aemeasurable
    (show Measurable (fun x : ℝ => x^2) by fun_prop).aestronglyMeasurable]
  simp_rw [neg_sq,he]

theorem matching {P : Measure ℝ} [IsProbabilityMeasure P] (h₁ : (∫ y, y ∂P) = 0)
    (h₂ : (∫ y, y^2 ∂P) = v) : MatchesGaussian (standardized P) 2 := by
  intro n hn
  have h : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases h with rfl|rfl|rfl
  · simp
  · simp only [pow_one]
    rw [standardized,whiten_mean _ _ h₁,integral_id_gaussianReal]
  · rw [standardized,integral_map (whiten_meas _).aemeasurable
      (show Measurable (fun x : ℝ => x^2) by fun_prop).aestronglyMeasurable,standardG_second]
    simp only [whiten,mul_pow,inv_pow,show (v₀:ℝ) = v from rfl,Real.sq_sqrt v_pos.le]
    rw [integral_const_mul,h₂,inv_mul_cancel₀ v_pos.ne']

theorem plus_grouped : ∃ e : ℝ, GaussianChiSquare (standardizedLaw (standardized positive) 10000) e ∧
    √e < 0.0038 := by
  let _ := positive_band.1
  exact grouped_chi (matching first_two.1 first_two.2.2.1) standardized_chi_plus chi_bound.2.le

theorem minus_grouped : ∃ e : ℝ, GaussianChiSquare (standardizedLaw (standardized negative) 10000) e ∧
    √e < 0.0038 := by
  let _ := negative_band.1
  exact grouped_chi (matching first_two.2.1 first_two.2.2.2) standardized_chi_minus chi_bound.2.le

theorem standard_upper_third : (∫ y in Ioi (0:ℝ), y^3 ∂standardG) = 2*u := by
  have hi := standardG_memLp.integrable (by norm_num)
  have hj := (standardG_power_lp 3).integrable (by norm_num)
  have hk : Integrable (fun y => 2*y-y^3) standardG := (hi.const_mul _).sub hj
  have h := gaussian_upper_parts standardG_memLp.integrable_sq hk (fun y => by
    convert (hasDerivAt_id' y).pow 2 using 1
    norm_num
    ring) 0
  rw [integral_sub (hi.const_mul 2).integrableOn hj.integrableOn,
    integral_const_mul,standard_upper_first] at h
  have he : u = phi 0 := by simp [u,stdPeak,phi_eq]
  linarith

theorem sign_third : (∫ y, y^3 ∂signBase (1/2)) = -(2*u) := by
  have hi := (standardG_power_lp 3).integrable (by norm_num)
  have h : (∫ y, y^3 ∂standardG) = 0 :=
    integral_odd_standardG (by fun_prop) (by intro y;ring)
  have he (y : ℝ) : y^3*signStep y =
      2*(Ioi (0:ℝ)).indicator (fun t => t^3) y - y^3 := by
    rcases lt_trichotomy y 0 with h₁|h₁|h₁
    · simp [signStep,not_lt.mpr h₁.le,h₁]
    · simp [h₁]
    · simp [signStep,h₁];ring
  rw [signBase_expectation (by norm_num) hi,h]
  simp_rw [he]
  rw [integral_sub ((hi.indicator measurableSet_Ioi).const_mul _) hi,
    integral_const_mul,integral_indicator measurableSet_Ioi,standard_upper_third,h]
  ring

theorem positive_third : (∫ y, y^3 ∂positive) = u*w := by
  have ht : |(1/2:ℝ)| ≤ 1 := by norm_num
  let _ := signBase_prob ht
  have hi := signBase_memLp ht
  have hj : Integrable (fun x => x^3) (signBase (1/2)) :=
    Integrable.of_integral_ne_zero (by rw [sign_third];exact neg_ne_zero.mpr (by have := u_pos;positivity))
  have h₁ : Integrable (fun x => x^3+(3*u)*x^2) (signBase (1/2)) :=
    hj.add (hi.integrable_sq.const_mul _)
  have h₂ := (hi.integrable (by norm_num)).const_mul (3*u^2)
  rw [positive,signSignal,← u_eq,integral_map (measurable_id'.add_const _).aemeasurable
    (show Measurable (fun x : ℝ => x^3) by fun_prop).aestronglyMeasurable]
  simp_rw [show ∀ x : ℝ, (x+u)^3 = x^3+(3*u)*x^2+3*u^2*x+u^3 by intro x;ring]
  rw [integral_add (f := fun x => x^3+(3*u)*x^2+3*u^2*x) (h₁.add h₂) (integrable_const _),
    integral_add h₁ h₂,integral_add hj (hi.integrable_sq.const_mul _),integral_const_mul,
    integral_const_mul,integral_const,probReal_univ,one_smul,sign_third,
    signBase_second ht,signBase_mean ht,← u_eq,w,v]
  ring

theorem third_unmatched : (∫ y, y^3 ∂negative) < (∫ y, y^3 ∂positive) := by
  rw [negative,integral_map measurable_neg.aemeasurable
    (show Measurable (fun x : ℝ => x^3) by fun_prop).aestronglyMeasurable]
  simp_rw [show ∀ x : ℝ, (-x)^3 = -x^3 by intro x;ring,integral_neg,positive_third]
  linarith [mul_pos u_pos w_pos]

end EqualGroups

end
end V8.RealModel
