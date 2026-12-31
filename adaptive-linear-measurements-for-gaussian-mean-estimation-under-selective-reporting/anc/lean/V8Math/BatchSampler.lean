import V8Math.BatchDraw
import V8Math.RegressSampler

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 235000
namespace V8.RealModel
noncomputable section

variable {I K S : Type} [Fintype I] [Fintype K] {n : ℕ}
    {A : (Fin n → ℝ) → Fin n → I → ℝ} {B : (Fin n → ℝ) → K → I → ℝ}
    {t : (I → ℝ) → Fin n → ℝ} {r s : ℝ}

/-- Rows in B are measurable functions of the previous answers alone.
    A zero row records an unused slot. -/
structure BatchHistory (A : (Fin n → ℝ) → Fin n → I → ℝ)
    (B : (Fin n → ℝ) → K → I → ℝ) (t : (I → ℝ) → Fin n → ℝ) : Prop where
  old_meas : Measurable A
  new_meas : Measurable B
  causal : AdaptiveRows (A ∘ t)
  record : recordAnswers (A ∘ t) = t
  old : ∀ a, OrthoBlock (A a)
  current : ∀ a, OrthoBlock (B a)
  perp : ∀ a, PerpBlocks (A a) (B a)

omit [Fintype K] in
theorem LinearPolicy.history [MeasurableSpace S] (d : LinearPolicy I n S) (seed : S)
    (mb : Measurable B) (ho : ∀ a, OrthoBlock (d.rows (seed,a)))
    (hb : ∀ a, OrthoBlock (B a)) (hp : ∀ a, PerpBlocks (d.rows (seed,a)) (B a)) :
    BatchHistory (fun a => d.rows (seed,a)) B (fun x => d.record (seed,x)) :=
  ⟨d.rows_meas seed,mb,d.adaptive seed,funext (d.recordAnswers_eq seed),ho,hb,hp⟩

def gainValue (B : (Fin n → ℝ) → K → I → ℝ) (t : (I → ℝ) → Fin n → ℝ)
    (i : I) (r : ℝ) (p : (I → ℝ) × (I → ℝ)) := batchGain B i r (t p.1) p.1

namespace BatchHistory

omit [Fintype K] in
theorem history_meas (h : BatchHistory A B t) : Measurable t := by
  rw [← h.record]
  exact h.causal.record_meas

theorem gain_meas (h : BatchHistory A B t) (i : I) (r : ℝ) :
    Measurable (gainValue B t i r) := by
  have hm : Measurable (fun p : (I → ℝ) × (I → ℝ) => (t p.1,p.1)) :=
    (h.history_meas.comp measurable_fst).prodMk measurable_fst
  unfold gainValue
  simpa only [Function.comp_def,Function.uncurry_apply_pair] using
    (batchGain_meas h.new_meas i r).comp hm

theorem pair_sampler (h : BatchHistory A B t) (i : I) (r s : ℝ) :
    ConditionalSampler (PairReference I) (fun p => t p.1)
      (fun p => (latentCoord i r s p,gainValue B t i r p)) (gaussianRows (I ⊕ I))
      (fun p => (batchMean A i r p.1 + rowRead (postRow (A p.1) i r s) p.2,
        rowRead (gainRow (B p.1) i r) p.2)) := by
  have h₁ := adaptive_sampler h.old_meas h.old h.causal h.record
  have h₂ := (h₁.indep (gaussianRows I)).reparam (splitVector_law I)
  let F := fun p : (Fin n → ℝ) × (I → ℝ) × (I → ℝ) =>
    (latentCoord i r s p.2,batchGain B i r p.1 p.2.1)
  have mf : Measurable F := by
    have ma : Measurable (fun p : (I → ℝ) × (I → ℝ) => latentCoord i r s p) := by
      unfold latentCoord;fun_prop
    have mm : Measurable (fun p : (Fin n → ℝ) × (I → ℝ) × (I → ℝ) => (p.1,p.2.1)) :=
      measurable_fst.prodMk measurable_snd.fst
    have hv := (batchGain_meas h.new_meas i r).comp mm
    simp only [Function.comp_def,Function.uncurry_apply_pair] at hv
    exact (ma.comp measurable_snd).prodMk hv
  have h₃ := h₂.transform mf
  simp only [F,id_eq,postRow_read,gainRow_read h.perp] at h₃
  exact h₃

theorem gain_sampler (h : BatchHistory A B t) (i : I) (hrs : r^2+s^2=1) (hr : r^2<1) :
    ConditionalSampler (PairReference I) (fun p => (t p.1,latentCoord i r s p))
      (gainValue B t i r) standardG
      (normalDraw (regressMean (batchMean A i r) (batchRemain A i r) (batchAmount B i r))
        (regressVar (batchRemain A i r) (batchAmount B i r))) :=
  regression_sampler (a := fun a => postRow (A a) i r s) (b := fun a => gainRow (B a) i r)
    (h.pair_sampler i r s) (batchMean_meas h.old_meas i r) (batchRemain_meas h.old_meas i r)
    (batchAmount_meas h.new_meas i r) (fun a => postRow_positive (h.old a) i hr)
    (fun a => postRow_norm (h.old a) i hrs) (fun a => gainRow_norm (h.current a) i r)
    (fun a => gainRow_cross (h.perp a) i r s)

end BatchHistory

end
end V8.RealModel
