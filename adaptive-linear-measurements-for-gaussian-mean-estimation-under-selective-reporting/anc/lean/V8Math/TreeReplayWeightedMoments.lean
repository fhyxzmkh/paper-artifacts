import V8Math.TreeReplayRawMoments
import V8Math.TreeReplayCountMoments
import V8Math.TreeWeightedError

open MeasureTheory ProbabilityTheory Set
set_option autoImplicit false
set_option maxHeartbeats 350000

namespace V8.RealModel
noncomputable section
namespace TreeSearchParameters

attribute [local instance] Classical.propDecidable

variable (c : TreeSearchParameters)

private theorem fourth_add_bound (a b : ℝ) : (a+b)^4 ≤ 8*(a^4+b^4) := by
  have h : (a+b)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a-b)]
  have hs := pow_le_pow_left₀ (sq_nonneg (a+b)) h 2
  nlinarith only [hs,sq_nonneg (a^2-b^2)]

theorem fixedPilot_searchReport (pilot : Reports c.pilotCount)
    (w : c.seedPoint × Reports c.searchCount) :
    (c.appendPilot pilot w).2 ∘ c.searchEmbedding = w.2 := by
  funext i
  change Fin.addCases (motive := fun _ => ℝ) w.2 pilot (Fin.castAdd c.pilotCount i) = _
  rw [Fin.addCases_left]

theorem fixedPilot_weightedCount_moments_for {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) :
    ∃ D₀ T : ℝ, 16384 ≤ D₀ ∧ 128 ≤ T ∧
      ∀ c : TreeSearchParameters, D₀ ≤ c.divisor → T ≤ c.t →
      ∀ {μ ε v : ℝ} {P : Measure ℝ}, InBand μ ε P → μ ∈ Icc (-1:ℝ) 1 → ε ∈ Ioc (0:ℝ) (1/2) →
      ∀ (pilot : Reports c.pilotCount), |c.pilotAverage pilot-(∫ x, x ∂P)| ≤ 1/(16*c.t) →
      Search.treeBaseTail c.t ≤ v → ∀ {A : Set ℝ}, A = Ioi v ∨ A = Iio (-v) →
      let ν := (uniformSample c.labelCount).prod (copies P c.searchCount)
      let L : ℝ := c.searchCount*P.real A
      let X := fun w : c.seedPoint × Reports c.searchCount => c.idealTailCount A (c.appendPilot pilot w)
      let Y := fun w : c.seedPoint × Reports c.searchCount => c.rawTailCount A (c.appendPilot pilot w)
      Integrable X ν ∧ Integrable Y ν ∧
        (∫ w, X w ∂ν) = (∫ w, Y w ∂ν) ∧
        Integrable (fun w => (X w-Y w)^2) ν ∧
        Integrable (fun w => (X w-L)^4) ν ∧ Integrable (fun w => (Y w-L)^4) ν ∧
        (∫ w, (X w-Y w)^2 ∂ν) ≤ ζ*L ∧
        (∫ w, (X w-L)^4 ∂ν)+(∫ w, (Y w-L)^4 ∂ν) ≤ 64*(L+L^2) := by
  obtain ⟨D₀,T,hD,hT,h⟩ := fixedPilot_totalError_moments hζ
  refine ⟨D₀,T,hD,hT,?_⟩
  intro c hDc hTc μ ε v P hp hμ he pilot hgood hv A hA ν L X Y
  let _ := hp.1
  let E := c.fixedPilot_totalError pilot A
  have ht : 1 ≤ c.t := by linarith only [hT,hTc]
  have hd := hD.trans hDc
  have hL : 0 ≤ L := mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  have mA : MeasurableSet A := hA.elim (fun h => h ▸ measurableSet_Ioi)
    (fun h => h ▸ measurableSet_Iio)
  have ⟨hY,hYm,hY4,hY4le⟩ := c.fixedPilot_rawTailCount_moments P pilot mA
  have ⟨hE0,hE2,hE4⟩ := h c hDc hTc hp hμ he pilot hgood hv hA
  have mE : Measurable E := c.fixedPilot_totalError_meas pilot mA
  have hb (w : c.seedPoint × Reports c.searchCount) :
      |E w| ≤ (c.blocks:ℝ)*(c.blockSize:ℝ)^3 := by
    unfold E fixedPilot_totalError
    rw [c.idealTailCount_error]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (fun b _ => c.fixedPilot_blockTailError_abs ht hd pilot A b w)).trans_eq
        (by simp))
  have hPow (m : ℕ) : Integrable (fun w => (E w)^m) ν := by
    apply Integrable.of_bound (mE.pow_const m).aestronglyMeasurable
      (((c.blocks:ℝ)*(c.blockSize:ℝ)^3)^m)
    exact ae_of_all _ (fun w => by
      rw [Real.norm_eq_abs,abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb w) m)
  have hIE : Integrable E ν := by simpa only [pow_one] using hPow 1
  have hXE : X = fun w => E w+Y w := by funext w; unfold X Y E fixedPilot_totalError; ring
  have hXE4 : (fun w => (X w-L)^4) = fun w => (E w+(Y w-L))^4 := by
    funext w
    rw [hXE]
    ring
  have mY : Measurable Y := by
    unfold Y
    simp_rw [c.fixedPilot_rawTailCount pilot A]
    exact Finset.measurable_fun_sum _ (fun i _ =>
      Measurable.ite (((measurable_pi_apply i).comp measurable_snd) mA)
        measurable_const measurable_const)
  have hYb (w : c.seedPoint × Reports c.searchCount) : |Y w-L| ≤ c.searchCount+L := by
    have hbound : Y w ∈ Icc (0:ℝ) c.searchCount := by
      unfold Y
      rw [c.fixedPilot_rawTailCount]
      refine ⟨Finset.sum_nonneg fun _ _ => by split <;> norm_num,?_⟩
      exact (Finset.sum_le_sum (fun i _ => show (if w.2 i ∈ A then (1:ℝ) else 0) ≤ 1 by
        split <;> norm_num)).trans_eq (by simp)
    have h := abs_sub_le (Y w) 0 L
    rw [sub_zero,zero_sub,abs_neg,abs_of_nonneg hbound.1,abs_of_nonneg hL] at h
    exact h.trans (add_le_add hbound.2 le_rfl)
  have hXI4 : Integrable (fun w => (X w-L)^4) ν := by
    rw [hXE4]
    apply Integrable.of_bound ((mE.add (mY.sub_const _)).pow_const 4).aestronglyMeasurable
      (((c.blocks:ℝ)*(c.blockSize:ℝ)^3+(c.searchCount+L))^4)
    exact ae_of_all _ (fun w => by
      rw [Real.norm_eq_abs,abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans
        (add_le_add (hb w) (hYb w))) 4)
  have hδ (w : c.seedPoint × Reports c.searchCount) : X w-Y w = E w := rfl
  refine ⟨hXE.symm ▸ (hIE.add hY),hY,?_,?_,hXI4,hY4,?_,?_⟩
  · rw [hXE,integral_add hIE hY,hE0,zero_add]
  · simp_rw [hδ]
    exact hPow 2
  · simp_rw [hδ]
    exact hE2
  · have hh : (∫ w, (X w-L)^4 ∂ν) ≤ 8*((∫ w, (E w)^4 ∂ν)+(∫ w, (Y w-L)^4 ∂ν)) := by
      have hi : Integrable (fun w => 8*((E w)^4+(Y w-L)^4)) ν := ((hPow 4).add hY4).const_mul _
      have hm := integral_mono hXI4 hi
        (fun w => by rw [congrFun hXE4 w]; exact fourth_add_bound _ _)
      rw [integral_const_mul,integral_add (hPow 4) hY4] at hm
      exact hm
    have hz0 : 0 ≤ ζ*L := mul_nonneg hζ.le hL
    have hz := mul_le_of_le_one_left hL hζ1
    have hz2 := pow_le_pow_left₀ hz0 hz 2
    linarith only [hh,hE4,hY4le,hz,hz2,hL,sq_nonneg L]

theorem fixedPilot_weightedCount_moments {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) :
    ∃ D₀ T : ℝ, 16384 ≤ D₀ ∧ 128 ≤ T ∧
      ∀ c : TreeSearchParameters, D₀ ≤ c.divisor → T ≤ c.t →
      ∀ {μ ε : ℝ} {P : Measure ℝ}, InBand μ ε P → μ ∈ Icc (-1:ℝ) 1 → ε ∈ Ioc (0:ℝ) (1/2) →
      ∀ (pilot : Reports c.pilotCount), |c.pilotAverage pilot-(∫ x, x ∂P)| ≤ 1/(16*c.t) →
      let ν := (uniformSample c.labelCount).prod (copies P c.searchCount)
      let w := fun x : c.seedPoint × Reports c.searchCount => c.idealWeight (c.appendPilot pilot x)
      Search.WeightedCountMoments ν P c.t ζ 64 w Prod.snd ∧
        Search.WeightedCountMoments ν (P.map (fun x => -x)) c.t ζ 64 w (fun x i => -x.2 i) := by
  obtain ⟨D₀,T,hD,hT,h⟩ := fixedPilot_weightedCount_moments_for hζ hζ1
  refine ⟨D₀,T,hD,hT,?_⟩
  intro c hDc hTc μ ε P hp hμ he pilot hgood ν w
  constructor
  · intro v hv
    have heqX (x : c.seedPoint × Reports c.searchCount) :
        Ranks.weightedUpperCount (w x) x.2 v = c.idealTailCount (Ioi v) (c.appendPilot pilot x) := by
      rw [c.idealTailCount_upper,c.fixedPilot_searchReport]
    have heqY (x : c.seedPoint × Reports c.searchCount) :
        Ranks.weightedUpperCount (fun _ => 1) x.2 v = c.rawTailCount (Ioi v) (c.appendPilot pilot x) := by
      rw [Ranks.weightedUpperCount_ones,c.rawTailCount_upper,c.fixedPilot_searchReport]
    simp only [heqX,heqY,Search.tailIntensity]
    exact h c hDc hTc hp hμ he pilot hgood hv (Or.inl rfl)
  · intro v hv
    have heqX (x : c.seedPoint × Reports c.searchCount) :
        Ranks.weightedUpperCount (w x) (fun i => -x.2 i) v =
          c.idealTailCount (Iio (-v)) (c.appendPilot pilot x) := by
      rw [c.idealTailCount_lower]
      congr 1
      funext i
      exact congrArg Neg.neg (congrFun (c.fixedPilot_searchReport pilot x).symm i)
    have heqY (x : c.seedPoint × Reports c.searchCount) :
        Ranks.weightedUpperCount (fun _ => 1) (fun i => -x.2 i) v =
          c.rawTailCount (Iio (-v)) (c.appendPilot pilot x) := by
      rw [Ranks.weightedUpperCount_ones,c.rawTailCount_lower]
      congr 2
      funext i
      exact congrArg Neg.neg (congrFun (c.fixedPilot_searchReport pilot x).symm i)
    have heq : (P.map (fun x : ℝ => -x)).real (Ioi v) = P.real (Iio (-v)) := by
      rw [Measure.real_def,Measure.map_apply measurable_neg measurableSet_Ioi]
      congr 2
      ext x
      change v < -x ↔ x < -v
      constructor <;> intro hh <;> linarith
    simp only [heqX,heqY,Search.tailIntensity,heq]
    exact h c hDc hTc hp hμ he pilot hgood hv (Or.inr rfl)

end TreeSearchParameters
end
end V8.RealModel

