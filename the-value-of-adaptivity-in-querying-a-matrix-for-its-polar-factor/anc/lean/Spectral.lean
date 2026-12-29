import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open Real MeasureTheory Filter Topology Set
namespace Polar
noncomputable section
/-- Positive solution of the scalar Dyson equation on the imaginary axis. -/
def mpRoot (t : ℝ) := (√(t^2+4)-t)/2

theorem mpRoot_pos (t : ℝ) : 0 < mpRoot t := by
  unfold mpRoot
  nlinarith [sq_sqrt (by positivity : 0 ≤ t^2+4),sqrt_nonneg (t^2+4)]

theorem mpRoot_eq (t : ℝ) : (mpRoot t)^2 + t * mpRoot t = 1 := by
  unfold mpRoot
  nlinarith only [sq_sqrt (by positivity : 0 ≤ t^2+4)]

theorem mpRoot_zero : Tendsto mpRoot atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun t => (mpRoot_pos t).le) ?_
    (tendsto_inv_atTop_zero (𝕜 := ℝ))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [← one_div,le_div_iff₀ ht]
  nlinarith [mpRoot_eq t]

theorem dyson_limit {t : ℝ} (ht : 0 < t) (m : ℕ → ℝ) (hm : ∀ n, 0 ≤ m n)
    (res : Tendsto (fun n => (m n)^2 + t*m n-1) atTop (𝓝 0)) :
    Tendsto m atTop (𝓝 (mpRoot t)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ha := res.abs.div_const t
  rw [abs_zero,zero_div] at ha
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ha
  filter_upwards with n
  simp only [Real.norm_eq_abs]
  rw [le_div_iff₀ ht,show m n^2 + t*m n-1 =
    (m n-mpRoot t)*(m n+mpRoot t+t) by nlinarith only [mpRoot_eq t],abs_mul]
  exact mul_le_mul_of_nonneg_left
    (le_trans (by linarith [hm n,mpRoot_pos t]) (le_abs_self _)) (abs_nonneg _)

def primitive (t : ℝ) := -mpRoot t - (mpRoot t)^3/3

theorem primitive_deriv (t : ℝ) :
    HasDerivAt primitive ((mpRoot t)^2) t := by
  have hp : 0 < t^2+4 := by positivity
  have hd : HasDerivAt mpRoot (-(mpRoot t)/√(t^2+4)) t := by
    have d := (((((hasDerivAt_id' t).pow 2).add_const 4).sqrt hp.ne').sub
      (hasDerivAt_id' t)).div_const 2
    unfold mpRoot
    convert d using 1
    (simp only [Pi.pow_apply]; field_simp; ring)
  have h := hd.neg.sub ((hd.pow 3).div_const 3)
  have hh : 0 < √(t^2+4) := by positivity
  have eq : mpRoot t * √(t^2+4) = 1+(mpRoot t)^2 := by
    have hroot : √(t^2+4) = 2*mpRoot t+t := by unfold mpRoot;ring
    rw [hroot]
    nlinarith only [mpRoot_eq t]
  unfold primitive
  convert h using 1
  (norm_num; field_simp; nlinarith only [congrArg (fun z => z*mpRoot t) eq])

theorem mp_normalization :
    (∫ t : ℝ in Ioi 0, (mpRoot t)^2) = 4/3 := by
  have ha : Tendsto primitive atTop (𝓝 0) := by
    unfold primitive
    simpa using mpRoot_zero.neg.sub ((mpRoot_zero.pow 3).div_const 3)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ => primitive_deriv t)
        (fun t _ => sq_nonneg _) ha]
  have h4 : √(4:ℝ) = 2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 4),sqrt_nonneg 4]
  norm_num [primitive,mpRoot,h4]

def resolventKernel (x t : ℝ) := x^2 / (t^2+x^2)

theorem kernel_integral (x : ℝ) :
    (∫ t : ℝ in Ioi 0, resolventKernel x t) = |x| * (π/2) := by
  by_cases hz : x=0
  · simp [hz,resolventKernel]
  have hp := abs_pos.mpr hz
  have hd (t : ℝ) : HasDerivAt (fun r => |x| * arctan (r/ |x|)) (resolventKernel x t) t := by
    have h := ((hasDerivAt_arctan (t/ |x|)).comp t ((hasDerivAt_id' t).div_const |x|)).const_mul |x|
    unfold resolventKernel
    convert h using 1
    all_goals first | rfl | (field_simp; simp [sq_abs]; ring)
  have ht : Tendsto (fun r => |x| * arctan (r/ |x|)) atTop (𝓝 (|x| * (π/2))) :=
    (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds |>.comp
      (tendsto_id.atTop_div_const hp)).const_mul _
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ => hd t)
    (fun t _ => by unfold resolventKernel; positivity) ht]
  simp
abbrev posLine : Measure ℝ := volume.restrict (Ioi 0)
def response (μ : Measure ℝ) (t : ℝ) := ∫ x, resolventKernel x t ∂μ
def axis (μ : Measure ℝ) (t : ℝ) := (1 - response μ t) / t

theorem cauchy_weight : Integrable (fun x : ℝ => 1/(1+x^2)) posLine := by
  exact integrableOn_Ioi_deriv_of_nonneg' (g:=arctan) (fun x _ => hasDerivAt_arctan x)
    (fun _ _ => by positivity) (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)

theorem kernel_majorant (x t : ℝ) :
    ‖resolventKernel x t‖ ≤ (1+x^2)*(1/(1+t^2)) := by
  unfold resolventKernel
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  by_cases hz : t^2+x^2=0
  · rw [hz,div_zero]; positivity
  have ht : 0 < t^2+x^2 := lt_of_le_of_ne (by positivity) (Ne.symm hz)
  field_simp
  nlinarith only [sq_nonneg t,sq_nonneg (x^2)]

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem product_integrable (hm : Integrable (fun x : ℝ => x^2) μ) :
    Integrable (Function.uncurry resolventKernel) (μ.prod posLine) := by
  refine (((integrable_const (1:ℝ)).add hm).mul_prod cauchy_weight).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold Function.uncurry resolventKernel
    fun_prop
  · exact ae_of_all _ (fun z => kernel_majorant z.1 z.2)

theorem response_integral (hm : Integrable (fun x : ℝ => x^2) μ) :
    (∫ t, response μ t ∂posLine) = (∫ x, |x| ∂μ)*(π/2) := by
  unfold response
  rw [← integral_integral_swap (f:=resolventKernel) (product_integrable hm)]
  simp_rw [show ∀ x, (∫ t, resolventKernel x t ∂posLine) = |x| * (π/2) from kernel_integral]
  rw [integral_mul_const]

theorem response_bounds (hm : Integrable (fun x : ℝ => x^2) μ)
    (hb : (∫ x : ℝ, x^2 ∂μ) ≤ 1) (t : ℝ) :
    response μ t ≤ 1 ∧ ‖response μ t‖ ≤ 2*(1/(1+t^2)) := by
  have ht (x : ℝ) : ‖resolventKernel x t‖ ≤ 1 := by
    unfold resolventKernel
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    by_cases hz : t^2+x^2=0
    · simp [hz]
    · rw [div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm hz))]
      nlinarith [sq_nonneg t]
  have hi : Integrable (fun x => resolventKernel x t) μ := by
    refine (integrable_const 1).mono' ?_ (ae_of_all _ ht)
    apply Measurable.aestronglyMeasurable
    unfold resolventKernel
    fun_prop
  unfold response
  constructor
  · have leq := integral_mono hi (integrable_const (1:ℝ))
      (show (fun x => resolventKernel x t) ≤ fun _ => (1:ℝ) from
       fun x => (le_abs_self _).trans (by simpa using ht x))
    simpa using leq
  · apply (norm_integral_le_integral_norm _).trans
    refine (integral_mono hi.norm (((integrable_const (1:ℝ)).add hm).mul_const (1/(1+t^2)))
       (fun x => kernel_majorant x t)).trans ?_
    simp only [Pi.add_apply,integral_mul_const, integral_add (integrable_const (1:ℝ)) hm,
      integral_const,probReal_univ,one_smul]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
/-- The limiting mean singular value from a scalar resolvent defect.
The measures may in particular be the mean empirical singular laws. -/
theorem mean_spectral_limit (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)]
    (hm : ∀ n, Integrable (fun x : ℝ => x^2) (ν n))
    (hb : ∀ n, (∫ x : ℝ, x^2 ∂ν n) ≤ 1)
    (defect : ∀ t : ℝ, 0 < t →
      Tendsto (fun n => (axis (ν n) t)^2 + t * axis (ν n) t - 1) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |x| ∂ν n) atTop (𝓝 (8/(3*π))) := by
  have point (t : ℝ) (ht : 0 < t) :
      Tendsto (fun n => response (ν n) t) atTop (𝓝 ((mpRoot t)^2)) := by
    have h := dyson_limit ht (fun n => axis (ν n) t)
      (fun n => div_nonneg (sub_nonneg.mpr (response_bounds (hm n) (hb n) t).1) ht.le)
      (defect t ht)
    have eq (n) : response (ν n) t = 1 - t * axis (ν n) t := by
      unfold axis; field_simp; ring
    simp_rw [eq]
    rw [show (mpRoot t)^2 = 1 - t*mpRoot t by linarith [mpRoot_eq t]]
    exact tendsto_const_nhds.sub (h.const_mul t)
  have hconv := tendsto_integral_of_dominated_convergence
    (μ:=posLine) (F:=fun n t => response (ν n) t) (f:=fun t => (mpRoot t)^2)
    (fun t => 2*(1/(1+t^2)))
    (fun n => (product_integrable (hm n)).integral_prod_right.aestronglyMeasurable)
    (cauchy_weight.const_mul 2)
    (fun n => ae_of_all _ fun t => (response_bounds (hm n) (hb n) t).2)
    ((ae_restrict_mem measurableSet_Ioi).mono (fun t ht => point t ht))
  have he (n) := response_integral (hm n)
  have hp : (∫ t, mpRoot t ^ 2 ∂posLine) = 4/3 := mp_normalization
  simp_rw [he,hp] at hconv
  have hs := hconv.div_const (π/2)
  have hx : π/2 ≠ 0 := by positivity
  simpa only [mul_div_cancel_right₀ _ hx,show (4/3:ℝ)/(π/2)=8/(3*π) by ring] using hs

/-- A finite-size sufficient criterion. After taking a normalized trace,
the real Gaussian integration-by-parts identity reads
1 - t*m = m^2 + variance - correction. The two error terms need only
one-sided bounds. This part does not assume a limiting spectral law. -/
theorem spectral_limit_of_trace (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)]
    (hm : ∀ n, Integrable (fun x : ℝ => x^2) (ν n))
    (hb : ∀ n, (∫ x : ℝ, x^2 ∂ν n) ≤ 1)
    (traceEq : ∀ t : ℝ, 0 < t → ∃ K : ℝ, ∀ n : ℕ, ∃ V W : ℝ,
       0 ≤ V ∧ V ≤ K/(n+1:ℝ) ∧ 0 ≤ W ∧ W ≤ K/(n+1:ℝ) ∧
       1 - t * axis (ν n) t = (axis (ν n) t)^2 + V - W) :
    Tendsto (fun n => ∫ x, |x| ∂ν n) atTop (𝓝 (8/(3*π))) := by
  refine mean_spectral_limit ν hm hb ?_
  intro t ht
  obtain ⟨K,h⟩ := traceEq t ht
  have htop : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun n : ℕ => K/((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using htop.inv_tendsto_atTop.const_mul K
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ lim
  filter_upwards with n
  obtain ⟨V,W,hv,bv,hw,bw,eq⟩ := h n
  rw [sub_zero,Real.norm_eq_abs,abs_le]
  constructor <;> linarith

end
end Polar

#print axioms Polar.mpRoot_pos
#print axioms Polar.mpRoot_eq
#print axioms Polar.mpRoot_zero
#print axioms Polar.dyson_limit
#print axioms Polar.primitive_deriv
#print axioms Polar.mp_normalization
#print axioms Polar.kernel_integral
#print axioms Polar.cauchy_weight
#print axioms Polar.kernel_majorant
#print axioms Polar.product_integrable
#print axioms Polar.response_integral
#print axioms Polar.response_bounds
#print axioms Polar.mean_spectral_limit
#print axioms Polar.spectral_limit_of_trace
