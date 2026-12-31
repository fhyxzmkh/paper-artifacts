import V8Math.OrthoBlock
import V8Math.LinearPolicy
import V8Math.SamplerNoise

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I S : Type} [Fintype I] [MeasurableSpace S] {n : ℕ}

def historyDraw (B : (Fin n → ℝ) → Fin n → I → ℝ)
    (p : (Fin n → ℝ) × (I → ℝ)) := rowMix (B p.1) p.1 + (p.2-spanPart (B p.1) p.2)

theorem historyDraw_meas {B : (Fin n → ℝ) → Fin n → I → ℝ} (hm : Measurable B) :
    Measurable (historyDraw B) := by
  apply Measurable.of_eval
  intro i
  simp only [historyDraw,spanPart,Pi.add_apply,Pi.sub_apply,rowMix,observeRows,rowRead]
  fun_prop

theorem redraw_block {B : Fin n → I → ℝ} (h : OrthoBlock B) (x y : I → ℝ) :
    redraw B x y = spanPart B x + (y - spanPart B y) := by
  rw [redraw,(residualMap_spec B).sub,h.residual,h.residual]
  abel

theorem adaptive_sampler {B : (Fin n → ℝ) → Fin n → I → ℝ} {t : (I → ℝ) → Fin n → ℝ}
    (hm : Measurable B) (ho : ∀ a, OrthoBlock (B a))
    (h : AdaptiveRows (B ∘ t)) (he : recordAnswers (B ∘ t) = t) :
    ConditionalSampler (gaussianRows I) t id (gaussianRows I) (historyDraw B) := by
  have mt : Measurable t := he ▸ h.record_meas
  have h₁ := adaptive_posterior_law h
  rw [he] at h₁
  have h₂ := (MeasurePreserving.mk (μa := gaussianRows I) mt rfl).prod
    (MeasurePreserving.id (gaussianRows I))
  have h₃ := historyDraw_meas hm
  refine ⟨mt,measurable_id,h₃,?_⟩
  rw [map_before_preserving h₂ (measurable_fst.prodMk h₃)]
  refine Eq.trans h₁.map_eq.symm ?_
  congr 1
  funext p
  rcases p with ⟨x,y⟩
  change (t x,redraw (B (t x)) x y) = (t x,rowMix (B (t x)) (t x)+(y-spanPart (B (t x)) y))
  have hx : observeRows (B (t x)) x = t x := congrFun he x
  rw [redraw_block (ho _),spanPart,hx]

namespace LinearPolicy

theorem fixedSeed_meas (d : LinearPolicy I n S) (s : S) :
    Measurable (fun x => d.record (s,x)) :=
  d.record_meas.comp (measurable_const.prodMk measurable_id)

omit [Fintype I] in
theorem rows_meas (d : LinearPolicy I n S) (s : S) : Measurable (fun a => d.rows (s,a)) :=
  d.measurable.comp (measurable_const.prodMk measurable_id)

theorem posterior (d : LinearPolicy I n S) (s : S)
    (ho : ∀ a, OrthoBlock (d.rows (s,a))) :
    ConditionalSampler (gaussianRows I) (fun x => d.record (s,x)) id (gaussianRows I)
      (historyDraw (fun a => d.rows (s,a))) :=
  adaptive_sampler (d.rows_meas s) ho (d.adaptive s) (funext (d.recordAnswers_eq s))

end LinearPolicy

end
end V8.RealModel
