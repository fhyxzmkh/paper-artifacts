import PolicyReward
import Chain
import Mathlib.MeasureTheory.Function.L2Space
open Real MeasureTheory Filter Topology
namespace Polar
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma sqrt_mean {g : Ω → ℝ} (ig : Integrable g μ) (ng : ∀ x, 0 ≤ g x) :
    Integrable (fun x => √(g x)) μ ∧ (∫ x, √(g x) ∂μ) ≤ √(∫ x, g x ∂μ) := by
  have h : Integrable (fun x => √(g x)) μ := by
    apply ((integrable_const (1:ℝ)).add ig).mono' ig.aemeasurable.sqrt.aestronglyMeasurable
    filter_upwards with x
    change ‖√(g x)‖ ≤ 1 + g x
    rw [Real.norm_of_nonneg (sqrt_nonneg _)]
    nlinarith [sq_sqrt (ng x),sq_nonneg (√(g x)-1)]
  refine ⟨h,le_sqrt_of_sq_le ?_⟩
  have hs : Integrable (fun x => √(g x)^2) μ := by simp_rw [sq_sqrt (ng _)];exact ig
  have e := mean_sq_le h hs
  simp_rw [sq_sqrt (ng _)] at e
  exact e

lemma eighth_mean {g : Ω → ℝ} (ig : Integrable g μ) (ng : ∀ x, 0 ≤ g x) :
    Integrable (fun x => quarter (√(g x))) μ ∧
    (∫ x, quarter (√(g x)) ∂μ) ≤ quarter (√(∫ x, g x ∂μ)) := by
  obtain ⟨i1,h1⟩ := sqrt_mean ig ng
  obtain ⟨i2,h2⟩ := sqrt_mean i1 (fun _ => sqrt_nonneg _)
  obtain ⟨i3,h3⟩ := sqrt_mean i2 (fun _ => sqrt_nonneg _)
  exact ⟨i3,h3.trans (sqrt_le_sqrt (h2.trans (sqrt_le_sqrt h1)))⟩

theorem condition_step {g m : Ω → ℝ} {z : ℝ} (ig : Integrable g μ)
    (ng : ∀ x, 0 ≤ g x) (im : Integrable m μ)
    (point : ∀ᵐ x ∂μ, m x ≤ (25/4)*quarter (√(g x)) + √z) :
    (∫ x, m x ∂μ) ≤ (25/4)*quarter (√(∫ x, g x ∂μ)) + √z := by
  obtain ⟨ie,he⟩ := eighth_mean ig ng
  have h := integral_mono_ae im ((ie.const_mul (25/4)).add (integrable_const (√z))) point
  simp only [Pi.add_apply] at h
  rw [integral_add (ie.const_mul _) (integrable_const _), integral_const_mul] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  linarith

omit [IsProbabilityMeasure μ] in
lemma rms_triangle {f g h : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hh : ∀ x, 0 ≤ h x) (mg : AEStronglyMeasurable g μ) (mh : AEStronglyMeasurable h μ)
    (ig : Integrable (fun x => g x ^ 2) μ) (ih : Integrable (fun x => h x ^ 2) μ)
    (lip : ∀ x, f x ≤ g x + h x) :
    √(∫ x, f x^2 ∂μ) ≤ √(∫ x, g x^2 ∂μ) + √(∫ x, h x^2 ∂μ) := by
  have g2 := (memLp_two_iff_integrable_sq mg).mpr ig
  have h2 := (memLp_two_iff_integrable_sq mh).mpr ih
  have ip : Integrable (fun x => g x * h x) μ := g2.integrable_mul h2
  have hs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f:=g) (g:=h) (ae_of_all _ hg) (ae_of_all _ hh) (by simpa using g2) (by simpa using h2)
  simp only [rpow_two,← sqrt_eq_rpow] at hs
  have hi := integral_mono_of_nonneg (f:=fun x => f x^2)
    (ae_of_all _ fun _ => sq_nonneg _) ((ig.add ih).add (ip.const_mul 2))
    (ae_of_all _ fun x => show f x ^ 2 ≤ g x^2 + h x^2 + 2*(g x*h x) from by
      nlinarith only [pow_le_pow_left₀ (hf x) (lip x) 2])
  have isum : Integrable (fun x => g x^2 + h x^2) μ := ig.add ih
  simp only [Pi.add_apply] at hi
  rw [integral_add isum (ip.const_mul _),integral_add ig ih,integral_const_mul] at hi
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [add_sq,sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  linarith only [hi,hs]

end
end Polar

#print axioms Polar.sqrt_mean
#print axioms Polar.eighth_mean
#print axioms Polar.condition_step
#print axioms Polar.rms_triangle
