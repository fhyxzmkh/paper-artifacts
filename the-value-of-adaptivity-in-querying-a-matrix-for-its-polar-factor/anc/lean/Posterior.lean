import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.FunProp

open ProbabilityTheory MeasureTheory
open InnerProductSpace
open scoped ENNReal
namespace Polar
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Replace exactly the complementary coordinates by an independent copy.
No hypothesis about independence of transformed random variables is used. -/
theorem gaussian_refresh (P : E →L[ℝ] E)
    (symm : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ) (idem : ∀ x, P (P x) = P x) :
    ((stdGaussian E).prod (stdGaussian E)).map
        (fun z : E × E => P z.1 + (z.2 - P z.2)) = stdGaussian E := by
  have hm : Measurable (fun z : E × E => P z.1 + (z.2 - P z.2)) := by fun_prop
  apply Measure.ext_of_charFun
  funext t
  have hnorm : ‖P t‖^2 + ‖t - P t‖^2 = ‖t‖^2 := by
    have h := symm t (P t)
    rw [idem, real_inner_self_eq_norm_sq] at h
    rw [norm_sub_sq_real]
    linarith
  calc
    _ = charFun (stdGaussian E) (P t) * charFun (stdGaussian E) (t - P t) := by
      rw [charFun_apply, charFun_apply, charFun_apply,
        integral_map hm.aemeasurable (by fun_prop), ← integral_prod_mul]
      apply integral_congr_ae
      filter_upwards with z
      simp only [inner_add_left, inner_sub_left, inner_sub_right, symm,
        Complex.ofReal_add, Complex.ofReal_sub, add_mul, Complex.exp_add]
    _ = _ := by
      simp only [charFun_stdGaussian]
      rw [← Complex.exp_add]
      congr 1
      have hc := congrArg (fun x : ℝ => (x : ℂ)) hnorm
      simp only [Complex.ofReal_add, Complex.ofReal_pow] at hc
      rw [← hc]
      ring

theorem lintegral_refresh (P : E →L[ℝ] E)
    (symm : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ) (idem : ∀ x, P (P x) = P x)
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂stdGaussian E) =
      ∫⁻ z, ∫⁻ w, f (P z + (w - P w)) ∂stdGaussian E ∂stdGaussian E := by
  have hm : Measurable (fun z : E × E => P z.1 + (z.2 - P z.2)) := by fun_prop
  conv_lhs => rw [← gaussian_refresh P symm idem, lintegral_map hf hm]
  exact lintegral_prod _ (hf.comp hm).aemeasurable

variable {H : Type*} [MeasurableSpace H]

/-- Test-function form of the joint transcript and posterior law.
R acts on a fresh standard Gaussian. Coordinates can be scaled after sampling. -/
def Posterior (hist : E → H) (m : H → E) (R : H → E →L[ℝ] E) : Prop :=
  ∀ f : H × E → ℝ≥0∞, Measurable f →
    (∫⁻ x, f (hist x,x) ∂stdGaussian E) =
      ∫⁻ x, ∫⁻ z, f (hist x,m (hist x) + R (hist x) z) ∂stdGaussian E ∂stdGaussian E

omit [BorelSpace E] in
theorem posterior_start :
    Posterior (fun _ : E => ()) (fun _ => 0) (fun _ => ContinuousLinearMap.id ℝ E) := by
  intro f _
  simp

/-- One arbitrary history-dependent innovation block. Measurability is
stated for the evaluation map, so no topology on the history is needed. -/
theorem posterior_update (hist : E → H) (m : H → E) (R P : H → E →L[ℝ] E)
    (old : Posterior hist m R) (hm : Measurable m)
    (hr : Measurable (fun u : H × E => R u.1 u.2))
    (hp : Measurable (fun u : H × E => P u.1 u.2))
    (symm : ∀ h x y, ⟪P h x, y⟫_ℝ = ⟪x, P h y⟫_ℝ)
    (idem : ∀ h x, P h (P h x) = P h x)
    (left : ∀ h x, P h (R h x) = P h x) (right : ∀ h x, R h (P h x) = P h x) :
    Posterior (fun x => (hist x, P (hist x) (x - m (hist x))))
      (fun h => m h.1 + h.2) (fun h => R h.1 - P h.1) := by
  intro f hf
  let g : H × E → ℝ≥0∞ := fun u => f ((u.1,P u.1 (u.2-m u.1)),u.2)
  have hg : Measurable g := by
    have a : Measurable (fun u : H × E => (u.1, u.2 - m u.1)) := by fun_prop
    exact hf.comp ((measurable_fst.prodMk (hp.comp a)).prodMk measurable_snd)
  let step : H × E → H × E := fun u => (u.1,P u.1 (u.2 - m u.1))
  have hstep : Measurable step :=
    measurable_fst.prodMk (hp.comp (measurable_fst.prodMk
      (measurable_snd.sub (hm.comp measurable_fst))))
  let k : H × E → E → ℝ≥0∞ := fun u w =>
    f (step u, m u.1 + (step u).2 + (R u.1 - P u.1) w)
  have hk : Measurable (Function.uncurry k) := by
    have me : Measurable (fun v : (H × E) × E => (v.1.1,v.2)) := by fun_prop
    exact hf.comp ((hstep.comp measurable_fst).prodMk
      (((hm.comp (measurable_fst.comp measurable_fst)).add
        (measurable_snd.comp (hstep.comp measurable_fst))).add ((hr.comp me).sub (hp.comp me))))
  refine (old g hg).trans (Eq.trans ?_ (old _ (hk.lintegral_prod_right (ν := stdGaussian E))).symm)
  apply lintegral_congr
  intro x
  let h := hist x
  have hfun : Measurable (fun z => g (h, m h + R h z)) := by fun_prop
  refine (lintegral_refresh (P h) (symm h) (idem h) hfun).trans ?_
  apply lintegral_congr
  intro z
  apply lintegral_congr
  intro w
  change g (h, m h + R h (P h z + (w - P h w))) = k (h,m h + R h z) w
  unfold k step
  simp [g,left,map_add,idem,right,add_assoc,sub_eq_add_neg]

/- Consequence used in Appendix D: averaging over the original histories,
a posterior completion recovers the original input distribution. -/
omit [BorelSpace E] in
theorem restored (hist : E → H) (m : H → E) (R : H → E →L[ℝ] E)
    (law : Posterior hist m R) {g : E → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, ∫⁻ z, g (m (hist x) + R (hist x) z) ∂stdGaussian E ∂stdGaussian E) =
      ∫⁻ x, g x ∂stdGaussian E :=
  (law (fun p => g p.2) (hg.comp measurable_snd)).symm

section Linear
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
lemma diff_apply (R P : E →L[ℝ] E) (x : E) : (R-P) x = R x - P x := rfl

/-- The zero innovation uses Lean's total division, so it is the zero map. -/
def lineProj (a : E) : E →L[ℝ] E :=
  (innerSL ℝ a).smulRight ((‖a‖^2)⁻¹ • a)

theorem line_formula (a x : E) :
    lineProj a x = (⟪a,x⟫_ℝ / ‖a‖^2) • a := by
  simp [lineProj,innerSL_apply_apply,smul_smul,div_eq_mul_inv]

theorem line_orthogonal (a : E) :
    (∀ x y, ⟪lineProj a x, y⟫_ℝ = ⟪x, lineProj a y⟫_ℝ) ∧
    (∀ x, lineProj a (lineProj a x) = lineProj a x) := by
  constructor
  · intro x y
    rw [line_formula,line_formula,real_inner_smul_left,real_inner_smul_right,real_inner_comm x a]
    ring
  · intro x
    by_cases h : a = 0
    · simp [h,line_formula]
    have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr h
    simp only [line_formula, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp

theorem line_nested (R : E →L[ℝ] E) (a : E)
    (rs : ∀ x y, ⟪R x,y⟫_ℝ = ⟪x,R y⟫_ℝ) (ri : ∀ x, R (R x) = R x) :
    (∀ x, lineProj (R a) (R x) = lineProj (R a) x) ∧
    (∀ x, R (lineProj (R a) x) = lineProj (R a) x) := by
  constructor
  · intro x; rw [line_formula,line_formula,← rs,ri]
  · intro x; rw [line_formula,map_smul,ri]

theorem scalar_transcript (R : E →L[ℝ] E) (a x m : E)
    (rs : ∀ y z, ⟪R y,z⟫_ℝ = ⟪y,R z⟫_ℝ) (ri : ∀ z, R (R z) = R z)
    (res : x-m = R x) :
    let b := lineProj (R a) (x-m)
    b = ((⟪a,x⟫_ℝ - ⟪a,m⟫_ℝ) / ‖R a‖^2) • R a ∧
    ⟪a,x⟫_ℝ = ⟪a,m⟫_ℝ + ⟪R a,b⟫_ℝ ∧
    x-(m+b) = (R - lineProj (R a)) x := by
  have h : ⟪R a,x-m⟫_ℝ = ⟪a,x⟫_ℝ - ⟪a,m⟫_ℝ := by
    rw [← inner_sub_right,rs,res,ri]
  dsimp only
  refine ⟨by rw [line_formula,h], ?_, ?_⟩
  · by_cases hz : R a = 0
    · rw [hz,inner_zero_left] at h
      rw [hz,inner_zero_left]; linarith
    have hn := norm_ne_zero_iff.mpr hz
    rw [line_formula,real_inner_smul_right,real_inner_self_eq_norm_sq,h,
      div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
    ring
  · rw [← sub_sub,res,diff_apply,(line_nested R a rs ri).1]

theorem residual_step (R P : E →L[ℝ] E)
    (rs : ∀ x y, ⟪R x,y⟫_ℝ = ⟪x,R y⟫_ℝ) (ri : ∀ x, R (R x) = R x)
    (ps : ∀ x y, ⟪P x,y⟫_ℝ = ⟪x,P y⟫_ℝ) (pi : ∀ x, P (P x) = P x)
    (left : ∀ x, P (R x) = P x) (right : ∀ x, R (P x) = P x) :
    (∀ x y, ⟪(R-P) x,y⟫_ℝ = ⟪x,(R-P) y⟫_ℝ) ∧
    (∀ x, (R-P) ((R-P) x) = (R-P) x) := by
  constructor
  · intro x y; simp only [diff_apply, inner_sub_left,inner_sub_right,rs,ps]
  · intro x; simp [ri,pi,left,right]

end Linear

theorem scalar_update (hist : E → H) (m : H → E) (R : H → E →L[ℝ] E)
    (a : H → E) (old : Posterior hist m R) (hm : Measurable m)
    (hr : Measurable (fun u : H × E => R u.1 u.2)) (ha : Measurable a)
    (rs : ∀ h x y, ⟪R h x,y⟫_ℝ = ⟪x,R h y⟫_ℝ)
    (ri : ∀ h x, R h (R h x) = R h x) :
    Posterior (fun x => (hist x, lineProj (R (hist x) (a (hist x))) (x-m (hist x))))
      (fun h => m h.1 + h.2) (fun h => R h.1 - lineProj (R h.1 (a h.1))) := by
  have hv : Measurable (fun h => R h (a h)) := hr.comp (measurable_id.prodMk ha)
  refine posterior_update hist m R (fun h => lineProj (R h (a h))) old hm hr ?_
    (fun _ => (line_orthogonal _).1) (fun _ => (line_orthogonal _).2)
    (fun h => (line_nested (R h) (a h) (rs h) (ri h)).1)
    (fun h => (line_nested (R h) (a h) (rs h) (ri h)).2)
  simp only [line_formula]
  generalize (fun h => R h (a h)) = v at *
  fun_prop

end
end Polar

#print axioms Polar.gaussian_refresh
#print axioms Polar.lintegral_refresh
#print axioms Polar.posterior_start
#print axioms Polar.posterior_update
#print axioms Polar.restored
#print axioms Polar.diff_apply
#print axioms Polar.line_formula
#print axioms Polar.line_orthogonal
#print axioms Polar.line_nested
#print axioms Polar.scalar_transcript
#print axioms Polar.residual_step
#print axioms Polar.scalar_update
