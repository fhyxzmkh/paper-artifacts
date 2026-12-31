import V8Math.AdaptiveRefresh
import V8Math.RedrawCoordinate
import V8Math.ComplexPairRows

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I] {n : ℕ} {B : (I → ℝ) → Fin n → I → ℝ}

def recordAnswers (B : (I → ℝ) → Fin n → I → ℝ) (x : I → ℝ) := observeRows (B x) x

theorem AdaptiveRows.record_meas (h : AdaptiveRows B) : Measurable (recordAnswers B) := by
  apply Measurable.of_eval
  intro j
  unfold recordAnswers observeRows rowRead
  apply Finset.measurable_sum
  intro i _
  exact ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp h.meas)).mul
    (measurable_pi_apply i)

theorem AdaptiveRows.record_refresh (h : AdaptiveRows B) (x y : I → ℝ) :
    recordAnswers B (refreshPath B (x,y)) = recordAnswers B x := by
  rw [recordAnswers,h.refresh_agree]
  exact funext (redraw_answers _ _ _)

theorem adaptive_posterior_law (h : AdaptiveRows B) :
    MeasurePreserving (fun p => (recordAnswers B p.1,refreshPath B p))
      ((gaussianRows I).prod (gaussianRows I))
      ((gaussianRows I).map (fun x => (recordAnswers B x,x))) := by
  have he : (fun p => (recordAnswers B p.1,refreshPath B p)) =
      (fun x => (recordAnswers B x,x)) ∘ refreshPath B := by
    funext p
    simp only [Function.comp_apply,h.record_refresh p.1 p.2]
  rw [he]
  exact (MeasurePreserving.mk (h.record_meas.prodMk measurable_id) rfl).comp (adaptive_refresh h)

theorem adaptive_posterior (h : AdaptiveRows B) {F : (Fin n → ℝ) × (I → ℝ) → ℝ}
    (hf : Measurable F) (hb : UniformBound F) :
    (∫ x, F (recordAnswers B x,x) ∂gaussianRows I) =
      ∫ x, ∫ y, F (recordAnswers B x,redraw (B x) x y) ∂gaussianRows I ∂gaussianRows I := by
  have hm : Measurable (fun x => (recordAnswers B x,x)) := h.record_meas.prodMk measurable_id
  have hv := adaptive_posterior_law h
  have hg := hf.comp hv.measurable
  obtain ⟨c,_,hc⟩ := hb
  have hi : Integrable (fun p => F (recordAnswers B p.1,refreshPath B p))
      ((gaussianRows I).prod (gaussianRows I)) :=
    Integrable.of_bound hg.aestronglyMeasurable c
      (ae_of_all _ fun _ => by rw [Real.norm_eq_abs];exact hc _)
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable,preserved_integral hv hf,
    integral_prod _ hi]
  rfl

end
end V8.RealModel
