import V8Math.GaussianScore

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem inv_phi_cont : Continuous (fun x => (phi x)⁻¹) :=
  phi_cont.inv₀ (fun x => (phi_pos x).ne')

theorem inv_phi_bound {x t : ℝ} (hx : x ∈ Ioc 0 t) :
    (phi x)⁻¹ ≤ (phi t)⁻¹*exp ((x-t)*t/2) := by
  rw [phi_eq,phi_eq,mul_inv,mul_inv,mul_assoc,← exp_neg,← exp_neg,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  nlinarith only [mul_nonneg hx.1.le (sub_nonneg.mpr hx.2)]

theorem inv_phi_integral {t : ℝ} (ht : 0 < t) :
    (∫ x in Ioc 0 t, (phi x)⁻¹) ≤ 2/(t*phi t) := by
  let f := fun x => exp ((x-t)*t/2)
  have hc : Continuous f := by unfold f;fun_prop
  have hd (x : ℝ) : HasDerivAt (fun u => 2/t*f u) (f x) x := by
    convert (((((hasDerivAt_id' x).sub_const t).mul_const t).div_const 2).exp).const_mul
      (2/t) using 1
    unfold f
    field_simp
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable 0 t)
  apply (setIntegral_mono_on (inv_phi_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul (phi t)⁻¹)
    measurableSet_Ioc (fun _ hx => inv_phi_bound hx)).trans
  rw [integral_const_mul,← intervalIntegral.integral_of_le ht.le,hi,
    show f t = 1 by simp [f],mul_one]
  have hp := phi_pos t
  apply (mul_le_mul_of_nonneg_left
    (sub_le_self _ (mul_nonneg (by positivity : 0 ≤ 2/t) (show 0 ≤ f 0 from (exp_pos _).le)))
    (inv_pos.mpr hp).le).trans_eq
  ring

end
end V8.RealModel
