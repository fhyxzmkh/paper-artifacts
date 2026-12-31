import V8Math.AxisRefresh

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem gaussian_stein {f g : ℝ → ℝ} (hf : Integrable f standardG) (hg : Integrable g standardG)
    (hi : Integrable (fun x => x*f x) standardG) (hd : ∀ x, HasDerivAt f (g x) x) :
    (∫ x, x*f x ∂standardG) = ∫ x, g x ∂standardG := by
  have h := gaussian_integrate_parts hf (g := fun x => g x-x*f x) (hg.sub hi)
    (fun x => by rw [add_sub_cancel];exact hd x)
  rw [integral_sub hg hi] at h
  exact (sub_eq_zero.mp h).symm

variable {κ : Type} [Fintype κ] {v : κ → ℝ} {F G : (κ → ℝ) → ℝ}

theorem unit_gaussian_stein (hv : rowRead v v = 1)
    (hf : Integrable F (gaussianRows κ)) (hg : Integrable G (gaussianRows κ))
    (hi : Integrable (fun x => rowRead v x * F x) (gaussianRows κ))
    (hd : ∀ x t, HasDerivAt (fun r : ℝ => F (x+r • v)) (G (x+t • v)) t) :
    (∫ x, rowRead v x * F x ∂gaussianRows κ) = ∫ x, G x ∂gaussianRows κ := by
  have hp := refreshAxis_preserving hv
  rw [refreshAxis_integral hv hi,refreshAxis_integral hv hg]
  simp_rw [refreshAxis_read hv]
  apply integral_congr_ae
  filter_upwards [(hp.integrable_comp_of_integrable hf).prod_right_ae,
    (hp.integrable_comp_of_integrable hg).prod_right_ae,
    (hp.integrable_comp_of_integrable hi).prod_right_ae] with x hfx hgx hix
  simp only [Function.comp_apply,refreshAxis_read hv] at hix
  exact gaussian_stein (f := fun y => F (refreshAxis v (x,y)))
    (g := fun y => G (refreshAxis v (x,y))) hfx hgx hix (hd (removeAxis v x))

theorem gaussianRows_stein (v : κ → ℝ)
    (hf : Integrable F (gaussianRows κ)) (hg : Integrable G (gaussianRows κ))
    (hi : Integrable (fun x => rowRead v x * F x) (gaussianRows κ))
    (hd : ∀ x t, HasDerivAt (fun r : ℝ => F (x+r • v)) (G (x+t • v)) t) :
    (∫ x, rowRead v x * F x ∂gaussianRows κ) = ∫ x, G x ∂gaussianRows κ := by
  by_cases hv : v = 0
  · subst v
    have he (x) : G x = 0 := by
      have h := hd x 0
      simp only [smul_zero,add_zero] at h
      exact h.unique (hasDerivAt_const (0:ℝ) (F x))
    simp [rowRead,he]
  let d := √(rowRead v v)
  let w := d⁻¹ • v
  have hd0 : 0 < d := Real.sqrt_pos_of_pos (rowRead_pos hv)
  have hw : rowRead w w = 1 := by
    rw [show w = d⁻¹ • v from rfl,rowRead_scale,rowRead_symm v,rowRead_scale,
      ← mul_assoc,← sq,inv_pow,show d^2 = rowRead v v from Real.sq_sqrt (rowRead_pos hv).le,
      inv_mul_cancel₀ (rowRead_pos hv).ne']
  have hc (x) : rowRead w x * (d*F x) = rowRead v x*F x := by
    rw [show w = d⁻¹ • v from rfl,rowRead_scale]
    field_simp
  have hj : Integrable (fun x => rowRead w x*(d*F x)) (gaussianRows κ) := by
    simp_rw [hc]
    exact hi
  have ha (x : κ → ℝ) (t : ℝ) :
      HasDerivAt (fun r : ℝ => d*F (x+r • w)) (G (x+t • w)) t := by
    have h := ((hd x (t*d⁻¹)).comp t ((hasDerivAt_id' t).mul_const d⁻¹)).const_mul d
    simp only [Function.comp_def,one_mul,← smul_smul,← show w = d⁻¹ • v from rfl] at h
    rwa [show d*(G (x+t • w)*d⁻¹) = G (x+t • w) by field_simp] at h
  have h := unit_gaussian_stein hw (hf.const_mul d) hg hj ha
  simp_rw [hc] at h
  exact h

end
end V8.RealModel
