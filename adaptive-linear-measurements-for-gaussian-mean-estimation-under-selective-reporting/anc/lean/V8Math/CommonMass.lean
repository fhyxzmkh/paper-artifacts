import V8Math.PilotGood
import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {P Q : Measure X} {c : ℝ}

/-- A common submeasure survives postprocessing and adding independent data.
    Mathlib's tvDist uses the unhalved variation norm. -/
def CommonMass (P Q : Measure X) (c : ℝ) : Prop :=
  ∃ M : Measure X, M ≤ P ∧ M ≤ Q ∧ c ≤ M.real univ

theorem CommonMass.relax {d : ℝ} (h : CommonMass P Q c) (hd : d ≤ c) : CommonMass P Q d := by
  obtain ⟨M,hp,hq,hm⟩ := h
  exact ⟨M,hp,hq,hd.trans hm⟩

theorem CommonMass.map (h : CommonMass P Q c) {f : X → Y} (mf : Measurable f) :
    CommonMass (P.map f) (Q.map f) c := by
  obtain ⟨M,hp,hq,hm⟩ := h
  refine ⟨M.map f,Measure.map_mono hp mf,Measure.map_mono hq mf,?_⟩
  rwa [Measure.real_def,Measure.map_apply mf MeasurableSet.univ,preimage_univ]

theorem CommonMass.prod (h : CommonMass P Q c) (ν : Measure Y) [IsProbabilityMeasure ν] :
    CommonMass (P.prod ν) (Q.prod ν) c := by
  obtain ⟨M,hp,hq,hm⟩ := h
  refine ⟨M.prod ν,Measure.prod_mono hp le_rfl,Measure.prod_mono hq le_rfl,?_⟩
  rwa [Measure.real_def,← univ_prod_univ,Measure.prod_prod,show ν univ = 1 from measure_univ,mul_one]

theorem CommonMass.variation [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : CommonMass P Q c) : tvDist P Q / 2 ≤ 1-c := by
  obtain ⟨M,hp,hq,hm⟩ := h
  let _ := isFiniteMeasure_of_le P hp
  have ht := tvDist_triangle P M Q
  rw [tvDist_comm P M,tvDist_of_le hp,tvDist_of_le hq,show P.real univ = 1 from probReal_univ,
    show Q.real univ = 1 from probReal_univ] at ht
  linarith

theorem CommonMass.risk [IsFiniteMeasure P] (h : CommonMass P Q c) (u : ℝ) {δ : X → ℝ}
    (hp : Integrable (fun x => (δ x-u)^2) P) (hq : Integrable (fun x => (δ x+u)^2) Q) :
    u^2*c ≤ ((∫ x, (δ x-u)^2 ∂P) + (∫ x, (δ x+u)^2 ∂Q))/2 := by
  obtain ⟨M,h₁,h₂,hm⟩ := h
  let _ := isFiniteMeasure_of_le P h₁
  have ha := integral_mono_measure h₁ (ae_of_all _ fun _ => sq_nonneg _) hp
  have hb := integral_mono_measure h₂ (ae_of_all _ fun _ => sq_nonneg _) hq
  have he : (∫ _ : X, (2*u^2) ∂M) ≤ ∫ x, (δ x-u)^2 + (δ x+u)^2 ∂M := by
    apply integral_mono (integrable_const _) ((hp.mono_measure h₁).add (hq.mono_measure h₂))
    intro x
    dsimp
    nlinarith [sq_nonneg (δ x)]
  rw [integral_const,smul_eq_mul,integral_add (hp.mono_measure h₁) (hq.mono_measure h₂)] at he
  linarith [mul_le_mul_of_nonneg_left hm (sq_nonneg u)]

theorem CommonMass.bounded_risk [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : CommonMass P Q c) (u : ℝ) {δ : X → ℝ}
    (mδ : Measurable δ) (hδ : ∀ x, δ x ∈ Icc (-1:ℝ) 1) :
    u^2*c ≤ ((∫ x, (δ x-u)^2 ∂P) + (∫ x, (δ x+u)^2 ∂Q))/2 := by
  have hi (μ : Measure X) [IsProbabilityMeasure μ] : MemLp δ 2 μ :=
    MemLp.of_bound mδ.aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs];exact abs_le.mpr (hδ x))
  exact h.risk u ((hi P).sub (memLp_const u)).integrable_sq
    ((hi Q).add (memLp_const u)).integrable_sq

end
end V8.RealModel
