import Paper.GaussianClaims

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Preprint.Gaussian
open Paper MeasureTheory Filter Topology Polynomial Set

def mass (R z : ℝ) := 1+(R-1)*gaussianSurvival z
def h (R z : ℝ) := (R-1)*standardGaussianDensity z/mass R z

variable {R ε : ℝ}

lemma mass_ge (hr : 1 < R) (z : ℝ) : 1 ≤ mass R z :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hr.le)
    (show 0 ≤ gaussianSurvival z from integral_nonneg fun _ => zero_le_one))

lemma positive (hr : 1 < R) (z : ℝ) : 0 < h R z := by
  have hφ : 0 < standardGaussianDensity z := by rw [standardGaussianDensity_eq]; positivity
  exact div_pos (mul_pos (sub_pos.mpr hr) hφ) (lt_of_lt_of_le zero_lt_one (mass_ge hr z))

/-- Standardized Gaussian projection when the odds constraint is tight. -/
theorem odds (hr : 1 < R) (p q z : ℝ) (hq : q = 1 - gaussianSurvival z)
    (h0 : 0 < q) (h1 : q < 1) (he : p*q = R*((1-p)*(1-q))) :
    standardGaussianDensity z * (p/(1-q) - (1-p)/q) = h R z := by
  have hq' : gaussianSurvival z = 1-q := by linarith
  have ht := lt_of_lt_of_le zero_lt_one (mass_ge hr z)
  unfold h
  rw [eq_div_iff ht.ne']
  have hh : 0 < 1-q := by linarith
  unfold mass
  rw [hq']
  field_simp
  linear_combination standardGaussianDensity z * he

theorem derivative (hr : 1 < R) (z : ℝ) :
    HasDerivAt (h R) (h R z*(h R z-z)) z := by
  have hm : 0 < mass R z := lt_of_lt_of_le zero_lt_one (mass_ge hr z)
  have hd : HasDerivAt (mass R) ((R-1)*(-standardGaussianDensity z)) z :=
    ((hasDerivAt_gaussianSurvival z).const_mul (R-1)).const_add 1
  have H := ((hasDerivAt_standardGaussianDensity z).const_mul (R-1)).div hd hm.ne'
  convert H using 1
  · rfl
  unfold h
  field_simp
  ring

theorem residual_decreases (hr : 1 < R) : StrictAnti (gaussianFirstResidual R) := by
  apply strictAnti_of_deriv_neg
  intro z
  have hd : HasDerivAt (gaussianFirstResidual R) (-mass R z) z := by
    have hh := (((hasDerivAt_standardGaussianDensity z).sub
      ((hasDerivAt_id' z).mul (hasDerivAt_gaussianSurvival z))).const_mul (R-1)).sub (hasDerivAt_id' z)
    convert hh using 1
    · rfl
    unfold mass
    ring
  rw [hd.deriv]
  linarith [mass_ge hr z]

theorem root (he : 0 < ε) (z : ℝ) :
    h (Real.exp ε) z = z ↔ z = gaussianMomentValue ε 1 := by
  have hr := Real.one_lt_exp_iff.mpr he
  have hm := lt_of_lt_of_le zero_lt_one (mass_ge hr z)
  rw [← gaussianFirstResidual_eq_zero_iff_momentValue he, h, div_eq_iff hm.ne']
  unfold gaussianFirstResidual mass
  constructor <;> intro H <;> linarith

theorem rescale (hr : 1 < R) (z : ℝ) :
    deriv (h R) z = (h R z/mass R z)*gaussianFirstResidual R z := by
  have hm := lt_of_lt_of_le zero_lt_one (mass_ge hr z)
  rw [(derivative hr z).deriv]
  have e : gaussianFirstResidual R z = (R-1)*standardGaussianDensity z-z*mass R z := by
    unfold gaussianFirstResidual mass
    ring
  rw [e]
  unfold h
  field_simp

theorem optimum (he : 0 < ε) (z : ℝ) (hne : z ≠ gaussianMomentValue ε 1) :
    h (Real.exp ε) z < gaussianMomentValue ε 1 := by
  let c := gaussianMomentValue ε 1
  let R := Real.exp ε
  have hr : 1 < R := Real.one_lt_exp_iff.mpr he
  have hc : gaussianFirstResidual R c = 0 := (gaussianFirstResidual_eq_zero_iff_momentValue he c).2 rfl
  have hfix : h R c = c := (root he c).2 rfl
  have ct : Continuous (h R) := continuous_iff_continuousAt.2 fun x => (derivative hr x).continuousAt
  have pos (x : ℝ) : 0 < h R x/mass R x :=
    div_pos (positive hr x) (lt_of_lt_of_le zero_lt_one (mass_ge hr x))
  change h R z < c
  rw [← hfix]
  rcases lt_or_gt_of_ne hne with hs | hs
  · have mono : StrictMonoOn (h R) (Iic c) := by
      apply strictMonoOn_of_deriv_pos (convex_Iic _) ct.continuousOn
      rw [interior_Iic]
      intro x hx
      rw [rescale hr x]
      exact mul_pos (pos x) (hc ▸ residual_decreases hr (show x < c from hx))
    exact mono (show z ∈ Iic c from hs.le) (mem_Iic.mpr le_rfl) hs
  · have anti : StrictAntiOn (h R) (Ici c) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici _) ct.continuousOn
      rw [interior_Ici]
      intro x hx
      rw [rescale hr x]
      exact mul_neg_of_pos_of_neg (pos x) (hc ▸ residual_decreases hr (show c < x from hx))
    exact anti (mem_Ici.mpr le_rfl) (show z ∈ Ici c from hs.le) hs

theorem tails (hr : 1 < R) {l : Filter ℝ}
    (hs : Tendsto (fun z : ℝ => z^2) l atTop) : Tendsto (h R) l (𝓝 0) := by
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (hs.const_mul_atTop (show (0:ℝ) < 1/2 by norm_num))
  have hu : Tendsto (fun z => (R-1)*standardGaussianDensity z) l (𝓝 0) := by
    simp_rw [standardGaussianDensity_eq]
    simpa [Function.comp_def, neg_mul] using
      (he.const_mul (Real.sqrt (2*Real.pi))⁻¹).const_mul (R-1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
  · exact fun z => (positive hr z).le
  · intro z
    have hp := standardGaussianDensity_nonneg z
    exact div_le_self (mul_nonneg (sub_nonneg.mpr hr.le) hp) (mass_ge hr z)

theorem tails_both (hr : 1 < R) :
    Tendsto (h R) atBot (𝓝 0) ∧ Tendsto (h R) atTop (𝓝 0) := by
  have t := tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)
  refine ⟨tails hr ?_,tails hr t⟩
  simpa [Function.comp_def] using t.comp (tendsto_neg_atBot_atTop (G := ℝ))

theorem rawSecond (hr : 1 < R) (z : ℝ) :
    (∫ x, x^2*gaussianThresholdWeight R (X-C z) x ∂standardGaussian) /
      (∫ x, gaussianThresholdWeight R (X-C z) x ∂standardGaussian) = 1+z*h R z := by
  let w := gaussianThresholdWeight R (X-C z)
  have h2 : (∫ x, (realHermitePolynomial 2).eval x*w x ∂standardGaussian) =
      (R-1)*(standardGaussianDensity z*z) := by
    unfold w
    rw [integral_gaussianThresholdWeight_line,← gaussianShiftPolynomialFunctional_apply 0,
      gaussianShiftPolynomialFunctional_hermite,integral_realHermitePolynomial_succ_Ioi 1,
      realHermitePolynomial_one,eval_X]
    norm_num
  have hi := gaussianThresholdWeight_polynomial_integrable hr.le (X-C z) (realHermitePolynomial 2)
  have hw : Integrable w standardGaussian := by
    simpa only [w,eval_one,one_mul] using gaussianThresholdWeight_polynomial_integrable hr.le (X-C z) 1
  have eq : (fun x : ℝ => x^2*w x) = fun x => (realHermitePolynomial 2).eval x*w x + w x := by
    funext x
    simp only [realHermitePolynomial_two,eval_sub,eval_pow,eval_X,eval_one]
    ring
  change (∫ x, x^2*w x ∂standardGaussian)/(∫ x, w x ∂standardGaussian) = _
  have m : (∫ x, w x ∂standardGaussian) = mass R z := gaussianThresholdWeight_line_mass _ _
  rw [eq,integral_add hi hw,h2,m]
  have hm := lt_of_lt_of_le zero_lt_one (mass_ge hr z)
  unfold h
  field_simp
  ring

end Preprint.Gaussian
