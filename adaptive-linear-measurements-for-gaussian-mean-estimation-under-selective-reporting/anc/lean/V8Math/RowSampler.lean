import V8Math.BatchRegression

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I X T : Type} [Fintype I] [MeasurableSpace T] [MeasurableSpace X]
    {P : Measure X} {t : X → T} {v : X → ℝ}

theorem ConditionalSampler.row {a : T → I → ℝ} {μ u : T → ℝ}
    (h : ConditionalSampler P t v (gaussianRows I) (fun p => μ p.1+rowRead (a p.1) p.2))
    (hm : Measurable μ) (hu : Measurable u) (ha : ∀ y, rowRead (a y) (a y) = u y) :
    ConditionalSampler P t v standardG (normalDraw μ u) := by
  refine ⟨h.observed,h.value,normalDraw_meas hm hu,?_⟩
  rw [h.joint]
  apply map_by_slices (P.map t) (measurable_fst.prodMk h.sample)
    (measurable_fst.prodMk (normalDraw_meas hm hu))
  intro y
  let f := fun z => (y,μ y+z)
  have mf : Measurable f := measurable_const.prodMk (measurable_const.add measurable_id')
  have he := congrArg (Measure.map f) (rowRead_law (a y))
  rw [Measure.map_map mf (rowRead_meas _),Measure.map_map mf (measurable_id'.const_mul _),
    normRow,ha] at he
  exact he

variable {K : Type} [Fintype K] {n : ℕ}
    {A : (Fin n → ℝ) → Fin n → I → ℝ} {B : (Fin n → ℝ) → K → I → ℝ}
    {hist : (I → ℝ) → Fin n → ℝ} {r s : ℝ}

namespace BatchHistory

theorem posterior_coord (h : BatchHistory A B hist) (i : I) (hrs : r^2+s^2=1) :
    ConditionalSampler (PairReference I) (fun p => hist p.1) (latentCoord i r s) standardG
      (normalDraw (batchMean A i r) (batchRemain A i r)) := by
  have hv := (h.pair_sampler i r s).transform (f := fun p => p.2.1) measurable_snd.fst
  exact ConditionalSampler.row (a := fun a => postRow (A a) i r s)
    hv (batchMean_meas h.old_meas i r) (batchRemain_meas h.old_meas i r)
    (fun a => postRow_norm (h.old a) i hrs)

theorem prior_gain (h : BatchHistory A B hist) (i : I) (r : ℝ) :
    ConditionalSampler (PairReference I) (fun p => hist p.1) (gainValue B hist i r) standardG
      (normalDraw (fun _ => 0) (batchAmount B i r)) := by
  have hv := (h.pair_sampler i r 0).transform (f := fun p => p.2.2) measurable_snd.snd
  apply ConditionalSampler.row (a := fun a => gainRow (B a) i r) _ measurable_const
    (batchAmount_meas h.new_meas i r) (fun a => gainRow_norm (h.current a) i r)
  simp only [zero_add]
  exact hv

theorem gain_before (h : BatchHistory A B hist) (i : I) (r : ℝ) :
    ConditionalView (fun p => hist p.1) (PairReference I) (gainValue B hist i r) (fun _ => 0) ∧
    ConditionalView (fun p => hist p.1) (PairReference I) (fun p => gainValue B hist i r p^2)
      (batchAmount B i r) := by
  have hv := h.prior_gain i r
  have hi := h.gain_lp i r
  have hn (a) : 0 ≤ batchAmount B i r a := by
    unfold batchAmount leverage
    positivity
  refine ⟨hv.normal_mean (hi.integrable (by norm_num)),?_⟩
  simpa only [sub_zero] using hv.normal_variance hi hn

end BatchHistory

end
end V8.RealModel
