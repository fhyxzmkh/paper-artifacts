import V8Math.EqualRisk
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

/-- The real Gaussian upper tail is the restriction, up to an additive
    constant, of a primitive of the negative entire Gaussian density. -/
theorem Q_analytic (x : ℝ) : AnalyticAt ℝ Q x := by
  let g (z : ℂ) := -(stdPeak:ℂ)*Complex.exp (-z^2/2)
  have hg : Differentiable ℂ g := by unfold g;fun_prop
  obtain ⟨F,hF⟩ := hg.isExactOn_univ
  have hf : Differentiable ℂ F := fun z => (hF z (mem_univ _)).differentiableAt
  let f (y : ℝ) := (F y).re
  have hd (y : ℝ) : HasDerivAt f (-phi y) y := by
    have h := (hF y (mem_univ _)).real_of_complex
    have he : g y = ↑(-phi y) := by
      rw [phi_eq]
      simp [g,stdPeak,Complex.ofReal_exp]
    rw [he,Complex.ofReal_re] at h
    exact h
  have hz (y : ℝ) : HasDerivAt (fun z => Q z-f z) 0 y := by
    simpa only [sub_self] using! (dQ y).sub (hd y)
  have hh := is_const_of_deriv_eq_zero (f := fun z => Q z-f z)
    (fun y => (hz y).differentiableAt) (fun y => (hz y).deriv)
  have he : Q = fun y => Q 0 - f 0 + f y := by
    funext y
    exact sub_eq_iff_eq_add.mp (hh y 0)
  have ha : AnalyticAt ℝ f x := (hf.analyticAt x).re_ofReal
  rw [he]
  exact analyticAt_const.add ha

/-- Membership in the smooth half-width observation class, including
    the actual reporting probability and its marginal. -/
def AnalyticBand (μ : ℝ) (P : Measure ℝ) : Prop :=
  InBand μ (1/2) P ∧ ∃ q : ℝ → ℝ, (∀ x, AnalyticAt ℝ q x) ∧
    (Monotone q ∨ Antitone q) ∧ LipschitzWith 1 q ∧ (∀ x, q x ∈ Icc (1/3) 1) ∧
    (∫ x, q x ∂gaussianReal μ 1) = 2/3 ∧
    P = (gaussianReal μ 1).withDensity (fun x => ENNReal.ofReal (1.5*q x))

theorem AnalyticBand.reflect {P : Measure ℝ} {μ : ℝ} (hp : AnalyticBand μ P) :
    AnalyticBand (-μ) (P.map (fun x => -x)) := by
  obtain ⟨hb,q,ha,hm,hl,hr,hi,he⟩ := hp
  have hn : MeasurePreserving (fun x => -x) (gaussianReal μ 1) (gaussianReal (-μ) 1) :=
    ⟨measurable_neg,gaussianReal_map_neg⟩
  refine ⟨hb.reflect,fun x => q (-x),fun x => (ha _).comp (analyticAt_id.neg),?_,?_,
    fun _ => hr _,?_,?_⟩
  · rcases hm with hm|hm
    · exact Or.inr fun _ _ h => hm (neg_le_neg h)
    · exact Or.inl fun _ _ h => hm (neg_le_neg h)
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_neg_neg] using hl.dist_le_mul (-x) (-y)
  · rw [preserved_integral hn (f := fun x => q (-x)) (hl.continuous.measurable.comp measurable_neg)]
    simpa using hi
  · rw [he]
    exact map_preserving_density hn
      ((hl.continuous.measurable.comp measurable_neg).const_mul _) (fun _ => by simp)

end
end V8.RealModel
