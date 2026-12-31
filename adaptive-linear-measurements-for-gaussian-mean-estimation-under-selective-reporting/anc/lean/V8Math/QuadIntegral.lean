import V8Math.QuadFiber

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {j : ℕ} {t : ℝ}

theorem quad_reduced_int (hj : j = 1 ∨ j = 2) (ht : |t| ≤ 0.022) :
    Integrable (quadReduced j t) standardG :=
  (quad_test_int hj t).integral_prod_left.congr (quad_condition hj ht)

theorem quad_reduced (hj : j = 1 ∨ j = 2) (ht : |t| ≤ 0.022) :
    (∫ p, millAt t p^j ∂gainLaw 0.012 signStep) = ∫ w, quadReduced j t w ∂standardG := by
  have hm : Measurable (fun p => millAt t p^j) := (millAt_meas _).pow_const _
  have h := (gain_density sign_shape mill_band).expect measurable_id hm
  simp only [id_eq] at h
  have hp : Measurable (fun p => millAt t p^j*fullWeight (shapeWeight 0.012 signStep) p) :=
    hm.mul (fullWeight_meas (sign_shape.weightMeas _))
  rw [h,preserved_integral turnPair_preserving hp]
  change (∫ p, quadTest j t p ∂groupG) = _
  rw [integral_prod _ (quad_test_int hj t)]
  exact integral_congr_ae (quad_condition hj ht)

def quadScale (j : ℕ) : ℝ := if j = 1 then 0.012 else 1
def quadIntegrand (j : ℕ) (t r : ℝ) :=
  phi (r+quadOffset t)*quadReduced j t (r+quadOffset t)/quadScale j

theorem quad_integrand_int (hj : j = 1 ∨ j = 2) (ht : |t| ≤ 0.022) :
    Integrable (quadIntegrand j t) := by
  have hi := gaussian_integrable_density (quad_reduced_int hj ht)
  have he := (measurePreserving_add_right volume (quadOffset t)).integrable_comp_of_integrable hi
  simp only [Function.comp_def,mul_comm _ (phi _)] at he
  exact he.div_const _

theorem quad_integral (hj : j = 1 ∨ j = 2) (ht : |t| ≤ 0.022) :
    (∫ p, millAt t p^j ∂gainLaw 0.012 signStep)/quadScale j = ∫ r, quadIntegrand j t r := by
  rw [quad_reduced hj ht,integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0),
    ← integral_add_right_eq_self _ (quadOffset t)]
  simp only [smul_eq_mul,quadIntegrand,phi,integral_div]

theorem quad_original {z : ℝ} (hz : |z| ≤ 2.25) :
    millA signStep z = (∫ r, quadIntegrand 1 (millUnit*z) r) ∧
    millB2 signStep z = (∫ r, quadIntegrand 2 (millUnit*z) r) := by
  constructor
  · simpa only [pow_one,quadScale,ite_true,millA] using
      quad_integral (Or.inl rfl) (mill_shift_small hz)
  simpa only [quadScale,show (2:ℕ) ≠ 1 by decide,ite_false,div_one,millB2] using
      quad_integral (Or.inr rfl) (mill_shift_small hz)

end
end V8.RealModel
