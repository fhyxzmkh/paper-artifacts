import V8Math.TreeReplayTailBridge
import V8Math.TreeReplayBlockLaw

open MeasureTheory ProbabilityTheory Set
set_option autoImplicit false
set_option maxHeartbeats 300000

namespace V8.RealModel
noncomputable section
namespace TreeSearchParameters

attribute [local instance] Classical.propDecidable

variable (c : TreeSearchParameters)

def localTailData (b : Fin c.blocks) (w : c.seedPoint × Reports c.searchCount) :
    Reports c.blockSize × Reports c.blockCoinCount :=
  (c.localReports b w.2,c.localCoins b w.1)

theorem localTailData_law (P : Measure ℝ) [IsProbabilityMeasure P] (b : Fin c.blocks) :
    MeasurePreserving (c.localTailData b)
      ((uniformSample c.labelCount).prod (copies P c.searchCount))
      ((copies P c.blockSize).prod (uniformSample c.blockCoinCount)) := by
  have hr : MeasurePreserving (c.localReports b) (copies P c.searchCount) (copies P c.blockSize) :=
    restrict_coordinate_law (fun _ => P) (c.blockReportEmbedding b)
  have hc : MeasurePreserving (c.localCoins b) (uniformSample c.labelCount) (uniformSample c.blockCoinCount) :=
    restrict_coordinate_law (fun _ => uniformCoin) (c.blockCoinEmbedding b)
  exact Measure.measurePreserving_swap.comp (hc.prod hr)

def blockWeightedHits (A : Set ℝ) (b : Fin c.blocks) (w : c.actualInput) : ℝ :=
  ∑ i : Fin c.blockSize, if w.2 (c.completeEmbedding (b,i)) ∈ A then
    c.fullWeight w (c.finalLabel (b,i)) else 0

def blockRawHits (A : Set ℝ) (b : Fin c.blocks) (w : c.actualInput) : ℝ :=
  ∑ i : Fin c.blockSize, if w.2 (c.completeEmbedding (b,i)) ∈ A then 1 else 0

def blockTailError (A : Set ℝ) (b : Fin c.blocks) (w : c.actualInput) : ℝ :=
  c.blockWeightedHits A b w-c.blockRawHits A b w

theorem fixedPilot_local_report (pilot : Reports c.pilotCount)
    (w : c.seedPoint × Reports c.searchCount) (b : Fin c.blocks) (i : Fin c.blockSize) :
    (c.appendPilot pilot w).2 (c.completeEmbedding (b,i)) = c.localReports b w.2 i := by
  change Fin.addCases (motive := fun _ => ℝ) w.2 pilot
    (Fin.castAdd c.pilotCount (c.blockReportEmbedding b i)) = _
  rw [Fin.addCases_left]
  rfl

theorem fixedPilot_blockTailError (pilot : Reports c.pilotCount) (A : Set ℝ)
    (b : Fin c.blocks) (w : c.seedPoint × Reports c.searchCount) :
    c.blockTailError A b (c.appendPilot pilot w) =
      Search.blockCountError c.blockPath (c.blockProb (c.pilotAverage pilot)) A
        (c.localTailData b w).1 (c.localTailData b w).2 := by
  unfold blockTailError blockWeightedHits blockRawHits Search.blockCountError
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [c.fixedPilot_local_report,c.fixedPilot_local_weight]
  simp only [localTailData]
  by_cases h : c.localReports b w.2 i ∈ A
  · simp [h]
  · simp [h]

def idealTailCount (A : Set ℝ) (w : c.actualInput) : ℝ :=
  ∑ i : Fin c.searchCount, if w.2 (c.searchEmbedding i) ∈ A then c.idealWeight w i else 0

def rawTailCount (A : Set ℝ) (w : c.actualInput) : ℝ :=
  ∑ i : Fin c.searchCount, if w.2 (c.searchEmbedding i) ∈ A then 1 else 0

theorem idealTailCount_error (A : Set ℝ) (w : c.actualInput) :
    c.idealTailCount A w-c.rawTailCount A w = ∑ b : Fin c.blocks, c.blockTailError A b w := by
  unfold idealTailCount rawTailCount
  rw [← Finset.sum_sub_distrib,← Equiv.sum_comp (treeReportsSplit c.searchCount c.blockPower),
    Fintype.sum_sum_type]
  have he (i : Fin c.remainder) :
      c.idealWeight w (treeReportsSplit c.searchCount c.blockPower (Sum.inr i)) = 1 := by
    unfold idealWeight
    rw [Equiv.symm_apply_apply]
  simp only [he,sub_self,Finset.sum_const_zero,add_zero]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  unfold blockTailError blockWeightedHits blockRawHits
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hw : c.idealWeight w (treeReportsSplit c.searchCount c.blockPower (Sum.inl (b,i))) =
      c.fullWeight w (c.finalLabel (b,i)) := by
    unfold idealWeight
    rw [Equiv.symm_apply_apply]
  rw [hw]
  rfl

theorem idealTailCount_upper (w : c.actualInput) (v : ℝ) :
    c.idealTailCount (Ioi v) w =
      Ranks.weightedUpperCount (c.idealWeight w) (w.2 ∘ c.searchEmbedding) v := rfl

theorem idealTailCount_lower (w : c.actualInput) (v : ℝ) :
    c.idealTailCount (Iio (-v)) w =
      Ranks.weightedUpperCount (c.idealWeight w) (fun i => -w.2 (c.searchEmbedding i)) v := by
  unfold idealTailCount Ranks.weightedUpperCount
  have hi (i : Fin c.searchCount) :
      w.2 (c.searchEmbedding i) < -v ↔ v < -w.2 (c.searchEmbedding i) := by
    constructor <;> intro h <;> linarith
  simp only [Set.mem_Iio,hi]

theorem rawTailCount_upper (w : c.actualInput) (v : ℝ) :
    c.rawTailCount (Ioi v) w = (Ranks.upperCount (w.2 ∘ c.searchEmbedding) v:ℝ) := by
  unfold rawTailCount
  rw [Ranks.upperCount_eq,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Set.mem_Ioi,Function.comp_def]
  split <;> norm_num

theorem rawTailCount_lower (w : c.actualInput) (v : ℝ) :
    c.rawTailCount (Iio (-v)) w = (Ranks.upperCount (fun i => -w.2 (c.searchEmbedding i)) v:ℝ) := by
  unfold rawTailCount
  rw [Ranks.upperCount_eq,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi : w.2 (c.searchEmbedding i) < -v ↔ v < -w.2 (c.searchEmbedding i) := by
    constructor <;> intro h <;> linarith
  simp only [Set.mem_Iio,hi]
  split <;> norm_num

theorem fixedPilot_tailError_power_integral (P : Measure ℝ) [IsProbabilityMeasure P]
    (pilot : Reports c.pilotCount) {A : Set ℝ} (mA : MeasurableSet A) (m : ℕ) (b : Fin c.blocks) :
    (∫ w : c.seedPoint × Reports c.searchCount,
      (c.blockTailError A b (c.appendPilot pilot w))^m
      ∂(uniformSample c.labelCount).prod (copies P c.searchCount)) =
      ∫ z : Reports c.blockSize × Reports c.blockCoinCount,
        (Search.blockCountError c.blockPath (c.blockProb (c.pilotAverage pilot)) A z.1 z.2)^m
        ∂(copies P c.blockSize).prod (uniformSample c.blockCoinCount) := by
  let μ := (uniformSample c.labelCount).prod (copies P c.searchCount)
  let f := fun z : Reports c.blockSize × Reports c.blockCoinCount =>
     (Search.blockCountError c.blockPath (c.blockProb (c.pilotAverage pilot)) A z.1 z.2)^m
  have hf : Measurable f := (Search.blockCountError_meas c.blockPath
    (c.blockProb_meas (c.pilotAverage pilot)) mA).pow_const m
  have h := integral_map (μ := μ) (c.localTailData_law P b).measurable.aemeasurable
    (f := f) hf.aestronglyMeasurable
  rw [(c.localTailData_law P b).map_eq] at h
  simp_rw [c.fixedPilot_blockTailError]
  exact h.symm

theorem fixedPilot_tailError_moment_small {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ D₀ T : ℝ, 16384 ≤ D₀ ∧ 128 ≤ T ∧
      ∀ c : TreeSearchParameters, D₀ ≤ c.divisor → T ≤ c.t →
      ∀ {μ ε v : ℝ} {P : Measure ℝ}, InBand μ ε P → μ ∈ Icc (-1:ℝ) 1 → ε ∈ Ioc (0:ℝ) (1/2) →
      ∀ (pilot : Reports c.pilotCount), |c.pilotAverage pilot-(∫ x, x ∂P)| ≤ 1/(16*c.t) →
      Search.treeBaseTail c.t ≤ v → ∀ {m : ℕ}, m = 2 ∨ m = 4 →
      ∀ {A : Set ℝ}, A = Ioi v ∨ A = Iio (-v) → ∀ b : Fin c.blocks,
      (∫ w : c.seedPoint × Reports c.searchCount, (c.blockTailError A b (c.appendPilot pilot w))^m
        ∂(uniformSample c.labelCount).prod (copies P c.searchCount)) ≤ ζ*((c.blockSize:ℝ)*P.real A) := by
  obtain ⟨D₀,T,hD,hT,h⟩ := blockMoment_uniform_small hζ
  refine ⟨D₀,T,hD,hT,?_⟩
  intro c hDc hTc μ ε v P hp hμ he pilot hgood hv m hm A hA b
  let _ := hp.1
  have mA : MeasurableSet A := hA.elim (fun h => h ▸ measurableSet_Ioi)
    (fun h => h ▸ measurableSet_Iio)
  rw [c.fixedPilot_tailError_power_integral P pilot mA]
  exact h c hDc hTc hp hμ he hgood hv hm hA

def localTailDataFromBlock (x : c.blockData) : Reports c.blockSize × Reports c.blockCoinCount :=
  (fun i => x (Sum.inr i),
    fun i => let u := c.blockLabelIndex.symm i
      x (Sum.inl ⟨⟨u.1.val,(u.1.isLt.trans_le c.depth_le).trans (Nat.lt_succ_self _)⟩,u.2⟩))

theorem localTailDataFromBlock_meas : Measurable c.localTailDataFromBlock := by
  apply Measurable.prodMk
  · exact Measurable.of_eval fun i => measurable_pi_apply (Sum.inr i)
  · exact Measurable.of_eval fun _ => measurable_pi_apply _

theorem localTailData_readBlocks (b : Fin c.blocks) (w : c.seedPoint × Reports c.searchCount) :
    c.localTailData b w = c.localTailDataFromBlock (c.readBlocks w b) := by
  rfl

theorem fixedPilot_tailError_iIndep (P : Measure ℝ) [IsProbabilityMeasure P]
    (pilot : Reports c.pilotCount) {A : Set ℝ} (mA : MeasurableSet A) :
    iIndepFun (fun b w => c.blockTailError A b (c.appendPilot pilot w))
      ((uniformSample c.labelCount).prod (copies P c.searchCount)) := by
  let f := fun x : c.blockData => Search.blockCountError c.blockPath (c.blockProb (c.pilotAverage pilot)) A
    (c.localTailDataFromBlock x).1 (c.localTailDataFromBlock x).2
  have hf : Measurable f := (Search.blockCountError_meas c.blockPath
    (c.blockProb_meas (c.pilotAverage pilot)) mA).comp c.localTailDataFromBlock_meas
  simp_rw [c.fixedPilot_blockTailError,c.localTailData_readBlocks]
  change iIndepFun (fun b w => f (c.readBlocks w b)) _
  have hh : iIndepFun (fun b (x : Fin c.blocks → c.blockData) => f (x b))
      (Measure.pi fun _ : Fin c.blocks => Measure.pi (c.blockCoordinateLaw P)) :=
    iIndepFun_pi (X := fun _ => f) (fun _ => hf.aemeasurable)
  exact iIndepFun_pullback (c.readBlocks_law P) (fun b => hf.comp (measurable_pi_apply b)) hh

theorem fixedPilot_tailError_mean (P : Measure ℝ) [IsProbabilityMeasure P]
    (ht : 1 ≤ c.t) (hD : 16384 ≤ c.divisor)
    (pilot : Reports c.pilotCount) {A : Set ℝ} (mA : MeasurableSet A) (b : Fin c.blocks) :
    (∫ w : c.seedPoint × Reports c.searchCount, c.blockTailError A b (c.appendPilot pilot w)
      ∂(uniformSample c.labelCount).prod (copies P c.searchCount)) = 0 := by
  have hi := c.fixedPilot_tailError_power_integral P pilot mA 1 b
  simp only [pow_one] at hi
  rw [hi]
  exact Search.blockCountError_global_mean (by unfold blockSize; positivity) c.blockPath
    (c.blockProb_meas (c.pilotAverage pilot)) (c.blockProb_mem (c.pilotAverage pilot))
    (c.blockPath_inverse_bound ht hD (c.pilotAverage pilot)) mA

theorem fixedPilot_tailError_power_integrable {μ ε v : ℝ} {P : Measure ℝ}
    (hp : InBand μ ε P) (hμ : μ ∈ Icc (-1:ℝ) 1) (he : ε ∈ Ioc (0:ℝ) (1/2))
    (ht : 128 ≤ c.t) (hD : 16384 ≤ c.divisor) (pilot : Reports c.pilotCount)
    (hgood : |c.pilotAverage pilot-(∫ x, x ∂P)| ≤ 1/(16*c.t)) (hv : Search.treeBaseTail c.t ≤ v)
    {m : ℕ} (hm : m = 2 ∨ m = 4) {A : Set ℝ} (hA : A = Ioi v ∨ A = Iio (-v))
    (b : Fin c.blocks) :
    Integrable (fun w : c.seedPoint × Reports c.searchCount =>
      (c.blockTailError A b (c.appendPilot pilot w))^m)
      ((uniformSample c.labelCount).prod (copies P c.searchCount)) := by
  let _ := hp.1
  have hi := (c.blockMoment_at_tail hp hμ he ht hD hgood hv hm hA).1
  simp_rw [c.fixedPilot_blockTailError]
  exact (c.localTailData_law P b).integrable_comp_of_integrable hi

end TreeSearchParameters
end
end V8.RealModel

