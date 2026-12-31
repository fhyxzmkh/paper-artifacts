import V8Math.BinaryEntropyRisk
import V8Math.FixedBasis

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open InformationTheory
variable {I : Type} [Fintype I] {n m : ℕ} {B : Fin n → I → ℝ}
    {P Q : Measure ℝ} {u ε η : ℝ} {v : NNReal}

theorem InBand.transport {w : ℝ} (hp : InBand u ε P) (e : ℝ ≃ᵐ ℝ)
    (he : MeasurePreserving e (gaussianReal u 1) (gaussianReal w 1)) :
    InBand w ε (P.map e) := by
  obtain ⟨hi,f,mf,hf,hd⟩ := hp
  have hm := mf.comp e.symm.measurable
  refine ⟨(Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr hi,
    f ∘ e.symm,hm,he.symm.quasiMeasurePreserving.ae hf,?_⟩
  rw [hd]
  ext s hs
  rw [Measure.map_apply e.measurable hs,withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs,← lintegral_indicator hs,← he.lintegral_comp
      (hm.ennreal_ofReal.indicator hs),← lintegral_indicator (e.measurable hs)]
  apply lintegral_congr
  intro z
  by_cases hz : e z ∈ s <;> simp [Set.indicator,hz]

theorem InBand.reflect (hp : InBand u ε P) : InBand (-u) ε (P.map (fun x => -x)) :=
  hp.transport (MeasurableEquiv.neg ℝ) ⟨measurable_neg,gaussianReal_map_neg⟩

def repetitions (I : Type) [Fintype I] (P : Measure ℝ) := Measure.pi (fun _ : I => P)

instance repetitions_prob (I : Type) [Fintype I] (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (repetitions I P) := by unfold repetitions;infer_instance

instance varianceRows_prob (I : Type) [Fintype I] (v : NNReal) :
    IsProbabilityMeasure (atVariance I v) := by unfold atVariance;infer_instance

theorem sameLaw_kl [IsProbabilityMeasure P] (hv : 0 < v) (ho : OrthoRows B)
    (hk : klDiv P (gaussianReal 0 v) ≤ ENNReal.ofReal η) (hz : (∫ x, x ∂P) = 0) :
    klDiv ((repetitions I P).map (observeRows B)) (atVariance (Fin n) v) ≤
      n*ENNReal.ofReal η := by
  have ht := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hk
  refine (paper_matrix hv ho (q := fun _ => P) (fun _ => ht) (fun _ => hz)).trans ?_
  rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun i _ => leverage_nonneg B i),
    leverage_trace ho,Fintype.card_fin,ENNReal.ofReal_natCast]
  exact mul_le_mul_of_nonneg_left hk bot_le

theorem reflect_KL [IsProbabilityMeasure P] (v : NNReal) :
    klDiv (P.map (fun x => -x)) (gaussianReal 0 v) ≤ klDiv P (gaussianReal 0 v) := by
  have h := klDiv_map_le P (gaussianReal 0 v) (show Measurable (fun x : ℝ => -x) from measurable_neg)
  rwa [gaussianReal_map_neg,neg_zero] at h

theorem reflect_center (hz : (∫ x, x ∂P) = 0) :
    (∫ x, x ∂P.map (fun y => -y)) = 0 := by
  rw [integral_map (show Measurable (fun x : ℝ => -x) from measurable_neg).aemeasurable
    measurable_id'.aestronglyMeasurable,integral_neg,hz,neg_zero]

def squareRisk (P : Measure ℝ) (u : ℝ) (f : (I → ℝ) → ℝ) :=
  ∫ x, (f x-u)^2 ∂repetitions I P

theorem ortho_rank_risk [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hv : 0 < v)
    (ho : OrthoRows B) (hη : 0 ≤ η)
    (hp : klDiv P (gaussianReal 0 v) ≤ ENNReal.ofReal η) (hz : (∫ x, x ∂P) = 0)
    (hq : klDiv Q (gaussianReal 0 v) ≤ ENNReal.ofReal η) (hw : (∫ x, x ∂Q) = 0)
    {δ : (Fin n → ℝ) → ℝ} (md : Measurable δ) (bd : UniformBound δ) (u : ℝ) :
    u^2*(1-2*(n*η)) ≤
      (squareRisk P u (fixedOutput B δ)+squareRisk Q (-u) (fixedOutput B δ))/2 := by
  have mb := observeRows_meas B
  let _ : IsProbabilityMeasure ((repetitions I P).map (observeRows B)) :=
    (Measure.isProbabilityMeasure_map_iff mb.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure ((repetitions I Q).map (observeRows B)) :=
    (Measure.isProbabilityMeasure_map_iff mb.aemeasurable).mpr inferInstance
  have h₁ := sameLaw_kl hv ho hp hz
  have h₂ := sameLaw_kl hv ho hq hw
  have he : n*ENNReal.ofReal η = ENNReal.ofReal (n*η) := by
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (n:ℝ)),ENNReal.ofReal_natCast]
  rw [he] at h₁ h₂
  have h := binary_KL_risk (by positivity) h₁ h₂ md bd u
  rw [integral_map mb.aemeasurable ((md.sub_const u).pow_const 2).aestronglyMeasurable,
    integral_map mb.aemeasurable ((md.sub_const (-u)).pow_const 2).aestronglyMeasurable] at h
  exact h

end
end V8.RealModel
