import V8Math.AdaptiveRows
import V8Math.MeasurableTransition

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 220000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I] {n : ℕ}

def nextRaw (B : (I → ℝ) → Fin (n+1) → I → ℝ) (x : I → ℝ) :=
  residualMap (pastRows (B x)) (B x (Fin.last n))

theorem AdaptiveRows.next_meas {B : (I → ℝ) → Fin (n+1) → I → ℝ} (h : AdaptiveRows B) :
    Measurable (nextRaw B) := by
  have hm : Measurable (fun x => (pastRows (B x),B x (Fin.last n))) :=
    h.cut.meas.prodMk ((measurable_pi_apply _).comp h.meas)
  unfold nextRaw
  simpa only [Function.comp_def] using (residualMap_meas (I := I) n).comp hm

theorem refresh_step {B : (I → ℝ) → Fin (n+1) → I → ℝ} (h : AdaptiveRows B)
    (x z y : I → ℝ) :
    refreshPath B (refreshPath (fun w => pastRows (B w)) (x,z),y) =
      refreshPath (fun w => pastRows (B w)) (x,exchangeAxis (nextRaw B x) (y,z)) := by
  have he := h.last_agree (x := x) (y := redraw (pastRows (B x)) x z) (redraw_answers _ _ _)
  simp only [refreshPath,he]
  exact redraw_step _ _ _ _

theorem refresh_permute (I : Type) [Fintype I] :
    MeasurePreserving (fun p : ((I → ℝ) × (I → ℝ)) × (I → ℝ) => (p.1.1,p.2,p.1.2))
      (((gaussianRows I).prod (gaussianRows I)).prod (gaussianRows I))
      ((gaussianRows I).prod ((gaussianRows I).prod (gaussianRows I))) :=
  ((MeasurePreserving.id (gaussianRows I)).prod Measure.measurePreserving_swap).comp
    (measurePreserving_prodAssoc _ _ _)

theorem adaptive_refresh {B : (I → ℝ) → Fin n → I → ℝ} (h : AdaptiveRows B) :
    MeasurePreserving (refreshPath B) ((gaussianRows I).prod (gaussianRows I)) (gaussianRows I) := by
  induction n with
  | zero =>
    have e : refreshPath B = Prod.snd := by
      funext p
      rw [refreshPath,redraw,residualMap,id_eq,add_sub_cancel]
    rw [e]
    exact measurePreserving_snd
  | succ n ih =>
    have hc := ih h.cut
    have hf := hc.prod (MeasurePreserving.id (gaussianRows I))
    have hg := (exchangeAxis_dep h.next_meas).comp (refresh_permute I)
    have hv := hc.comp hg
    apply preserved_cancel hf h.refresh_meas
    have he :
        refreshPath B ∘ Prod.map (refreshPath (fun x => pastRows (B x))) id =
          refreshPath (fun x => pastRows (B x)) ∘
          ((fun p => (p.1,exchangeAxis (nextRaw B p.1) p.2)) ∘
            fun p : ((I → ℝ) × (I → ℝ)) × (I → ℝ) => (p.1.1,p.2,p.1.2)) := by
      funext p
      exact refresh_step h p.1.1 p.1.2 p.2
    rw [he]
    exact hv

end
end V8.RealModel
