import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

open ProbabilityTheory MeasureTheory Real Filter Topology
namespace Polar
noncomputable section

abbrev γ := gaussianReal 0 1
abbrev density := gaussianPDFReal 0 1

theorem density_deriv (x : ℝ) : HasDerivAt density (-(density x * x)) x := by
  simp only [density, gaussianPDFReal_def, NNReal.coe_one, sub_zero, mul_one]
  have hd := (((((hasDerivAt_id' x).pow 2).neg).div_const (2:ℝ)).exp).const_mul
    (√(2*π))⁻¹
  convert hd using 1
  simp only [Pi.pow_apply,Pi.neg_apply]
  ring

theorem weight_integrable {g : ℝ → ℝ} (hg : Integrable g γ) :
    Integrable (fun x => density x * g x) := by
  unfold γ at hg
  rw [gaussianReal, ite_eq_right (by norm_num : (1:NNReal) ≠ 0)] at hg
  have h := (integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF 0 1) (ae_of_all _ (fun _ => gaussianPDF_lt_top))).mp hg
  simpa [density,gaussianPDF,gaussianPDFReal_nonneg] using h

theorem stein {g g' : ℝ → ℝ} (D : ∀ x, HasDerivAt g (g' x) x)
    (ig : Integrable g γ) (ig' : Integrable g' γ)
    (ix : Integrable (fun x => x * g x) γ) :
    (∫ x, x * g x ∂γ) = ∫ x, g' x ∂γ := by
  have hmul : Integrable ((fun x => -(density x * x)) * g) := by
    simpa [Pi.mul_def,mul_assoc] using (weight_integrable ix).neg
  have eq := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u:=density) (v:=g) (v':=g') (u':=fun x => -(density x * x))
    (fun x _ => density_deriv x) (fun x _ => D x)
    (weight_integrable ig') hmul (weight_integrable ig)
  unfold γ
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0),
      integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)]
  simpa [density,smul_eq_mul,neg_mul,mul_assoc,integral_neg] using eq.symm

theorem gaussian_scale_deriv {f g : ℝ → ℝ} (D : ∀ x, HasDerivAt f (g x) x)
    (hgc : Continuous g) (a M : ℝ) (bound : ∀ x, ‖g x‖ ≤ M)
    (int : Integrable (fun x => f (a*x)) γ) :
    Integrable (fun x => x*g (a*x)) γ ∧
    HasDerivAt (fun t => ∫ x, f (t*x) ∂γ) (∫ x, x*g (a*x) ∂γ) a := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (D x).continuousAt
  have iid : Integrable (fun x : ℝ => x) γ :=
    (memLp_id_gaussianReal 1).integrable (by norm_num)
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun t x => f (t*x)) (F':=fun t x => x*g (t*x))
    (bound:=fun x => ‖x‖*M) (s:=Set.univ) (by simp) ?_ int ?_ ?_ (iid.norm.mul_const M) ?_
  · exact Eventually.of_forall fun t => (show Continuous (fun x => f (t*x)) by fun_prop).aestronglyMeasurable
  · exact (show Continuous (fun x => x*g (a*x)) by fun_prop).aestronglyMeasurable
  · filter_upwards with x
    intro t _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (bound _) (norm_nonneg _)
  · filter_upwards with x
    intro t _
    simpa [mul_comm,Function.comp_def] using (D (t*x)).comp t ((hasDerivAt_id' t).mul_const x)

theorem variance_derivative {f g h : ℝ → ℝ}
    (D : ∀ x, HasDerivAt f (g x) x) (D' : ∀ x, HasDerivAt g (h x) x)
    (hc : Continuous h) {M N : ℝ}
    (bg : ∀ x, ‖g x‖ ≤ M) (bh : ∀ x, ‖h x‖ ≤ N)
    {s : ℝ} (hs : 0 < s) (int : Integrable (fun x => f (√s*x)) γ) :
    HasDerivAt (fun t => ∫ x, f (√t*x) ∂γ)
      ((∫ x, h (√s*x) ∂γ)/2) s := by
  have gc : Continuous g := continuous_iff_continuousAt.mpr fun x => (D' x).continuousAt
  obtain ⟨ix,hd⟩ := gaussian_scale_deriv D gc _ _ bg int
  have ig : Integrable (fun x => g (√s*x)) γ :=
    (integrable_const M).mono'
      (show Continuous (fun x => g (√s*x)) by fun_prop).aestronglyMeasurable
      (ae_of_all _ fun _ => bg _)
  have ih : Integrable (fun x => h (√s*x)) γ :=
    (integrable_const N).mono'
      (show Continuous (fun x => h (√s*x)) by fun_prop).aestronglyMeasurable
      (ae_of_all _ fun _ => bh _)
  have eq := stein (g:=fun x => g (√s*x)) (g':=fun x => √s*h (√s*x))
    (fun x => by simpa [Function.comp_def,mul_comm] using
      (D' (√s*x)).comp x ((hasDerivAt_id' x).const_mul (√s)))
    ig (ih.const_mul (√s)) ix
  rw [integral_const_mul] at eq
  rw [eq] at hd
  have a := hd.comp s (Real.hasDerivAt_sqrt hs.ne')
  convert a using 1
  · rfl
  have hp : 0 < √s := by positivity
  field_simp

theorem normalized_heat {f g h : ℝ → ℝ}
    (D : ∀ x, HasDerivAt f (g x) x) (D' : ∀ x, HasDerivAt g (h x) x)
    (hc : Continuous h) {M N : ℝ}
    (bg : ∀ x, ‖g x‖ ≤ M) (bh : ∀ x, ‖h x‖ ≤ N)
    {s p : ℝ} (hs : 0 < s) (hp : 0 < p)
    (int : Integrable (fun x => f (√(s/p)*x)) γ) :
    HasDerivAt (fun t => (∫ x, f (√(t/p)*x) ∂γ)/p)
      ((∫ x, h (√(s/p)*x) ∂γ)/(2*p^2)) s := by
  have a := variance_derivative D D' hc bg bh (div_pos hs hp) int
  convert (a.comp s ((hasDerivAt_id' s).div_const p)).div_const p using 1
  · rfl
  field_simp

end
end Polar

#print axioms Polar.density_deriv
#print axioms Polar.weight_integrable
#print axioms Polar.stein
#print axioms Polar.gaussian_scale_deriv
#print axioms Polar.variance_derivative
#print axioms Polar.normalized_heat
