import Paper.HalfCubeJoint
import Paper.HalfCubeOddExperiment
import Paper.HalfCubeFixedNormal

open Filter Topology MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace Paper

variable {T : ℕ}

noncomputable def halfCubeOddBlockAdvantage {ε : ℝ} (hε : 0 ≤ ε) (hT : Odd T)
    (m : ℕ) (V W : Finset (Fin T)) : ℝ :=
  expect (halfCubeMask hε hT).channel (halfCubeOddPopulation false m W) (blockOppositeEvent V W) -
  expect (halfCubeMask hε hT).channel (halfCubeOddPopulation true m W) (blockOppositeEvent V W)

theorem halfCubeOddBlockAdvantage_le_D {ε : ℝ} (hε : 0 ≤ ε) (hT : Odd T)
    (m : ℕ) (V W : Finset (Fin T)) :
    halfCubeOddBlockAdvantage hε hT m V W ≤ D (halfCubeMask hε hT).channel (2 * m + 1) := by
  let Q := (halfCubeMask hε hT).channel
  let A := halfCubeOddPopulation false m W
  let B := halfCubeOddPopulation true m W
  apply (acceptance_sub_le_TV (releaseMass Q A) (releaseMass Q B) _
    ((releaseMass_sum Q A).trans (releaseMass_sum Q B).symm) ?_).trans
  · exact (D_le_iff Q _ (D Q _)).1 le_rfl _ _ (halfCubeOddPopulation_counts m W)
  · intro k
    unfold blockOppositeEvent
    split <;> norm_num [Set.mem_Icc]

theorem tendsto_halfCubeFixedEvenAdvantage {ε : ℝ} (hε : 0 < ε) (hT : Odd T)
    (t : Fin T) {V W : Finset (Fin T)} (hVW : Disjoint V W) (hV : 0 < V.card) (hW : 0 < W.card) :
    Tendsto (fun m => halfCubeBlockAdvantage hε.le hT m V W) atTop
      (𝓝 (2 / Real.pi * Real.arcsin (halfCubeFixedCorrelation hε.le hT t V W))) := by
  let ν : Measure (EuclideanSpace ℝ (Fin 2)) := halfCubeFixedGaussian hε.le hT t V W
  have hμ := tendsto_halfCubeFixedBlockPairProbability tendsto_id hε.le hT t hVW hV hW
  have hp := (ENNReal.continuousAt_toReal (measure_ne_top ν (halfCubeQuadrantEvent 1))).tendsto.comp
    (tendsto_halfCubeFixedQuadrantEvent hε hT t hVW hV hW one_ne_zero hμ)
  have hn := (ENNReal.continuousAt_toReal (measure_ne_top ν (halfCubeQuadrantEvent (-1)))).tendsto.comp
    (tendsto_halfCubeFixedQuadrantEvent hε hT t hVW hV hW (by norm_num : (-1 : ℝ) ≠ 0) hμ)
  have h := hp.sub hn
  rw [halfCubeFixedGaussian_arcsin_difference hε hT t hVW hV hW] at h
  refine h.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun m hm => ?_)
  symm
  exact halfCubeBlockAdvantage_eq_quadrants hε.le hT hm hVW hV hW

theorem tendsto_halfCubeFixedOddAdvantage {ε : ℝ} (hε : 0 < ε) (hT : Odd T)
    (t : Fin T) {V W : Finset (Fin T)} (hVW : Disjoint V W) (hV : 0 < V.card) (hW : 0 < W.card) :
    Tendsto (fun m => halfCubeOddBlockAdvantage hε.le hT m V W) atTop
      (𝓝 (2 / Real.pi * Real.arcsin (halfCubeFixedCorrelation hε.le hT t V W))) := by
  let ν := halfCubeFixedGaussian hε.le hT t V W
  have hμ := tendsto_halfCubeFixedBlockPairProbability tendsto_id hε.le hT t hVW hV hW
  have hAug (b : Bool) := tendsto_augmentedFiniteProductProbability tendsto_id
    (halfCubePairWeight hε.le hT) (halfCubeBlockPair V W) (halfCubeMask hε.le hT).weight
    (halfCubeOddExtra b V W) (halfCubePairWeight_nonneg hε.le hT) (halfCubePairWeight_sum hε.le hT)
    (halfCubeMask hε.le hT).nonneg (halfCubeMask hε.le hT).mass ν hμ
  have hp := (ENNReal.continuousAt_toReal (measure_ne_top (ν : Measure _) (halfCubeQuadrantEvent 1))).tendsto.comp
    (tendsto_halfCubeFixedQuadrantEvent hε hT t hVW hV hW one_ne_zero (hAug false))
  have hn := (ENNReal.continuousAt_toReal (measure_ne_top (ν : Measure _) (halfCubeQuadrantEvent (-1)))).tendsto.comp
    (tendsto_halfCubeFixedQuadrantEvent hε hT t hVW hV hW (by norm_num : (-1 : ℝ) ≠ 0) (hAug true))
  have h := hp.sub hn
  rw [halfCubeFixedGaussian_arcsin_difference hε hT t hVW hV hW] at h
  refine h.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun m hm => ?_)
  exact congrArg₂ (· - ·)
    (halfCubeOddPopulation_paired_quadrant hε.le hT false hm hVW hV hW)
    (halfCubeOddPopulation_paired_quadrant hε.le hT true hm hVW hV hW)

theorem halfCube_liminf_fixed_dimension {T : ℕ} (hT : Odd T) (h3 : 3 ≤ T)
    {ε : ℝ} (hε : 0 < ε) :
    0 < liminf (fun n => ((D (halfCubeMask hε.le hT).channel n : ℝ) : EReal)) atTop := by
  let t : Fin T := ⟨0, by omega⟩
  let V := halfCubeFirstBlock T
  let W := halfCubeSecondBlock T
  have hVW : Disjoint V W := halfCubeBlocks_disjoint T
  have hV : 0 < V.card := (halfCubeBlocks_card_pos h3).1
  have hW : 0 < W.card := (halfCubeBlocks_card_pos h3).2
  let r := halfCubeFixedCorrelation hε.le hT t V W
  let b := 2 / Real.pi * Real.arcsin r
  have hb : 0 < b := mul_pos (div_pos (by norm_num) Real.pi_pos)
    (Real.arcsin_pos.2 (halfCubeFixedCorrelation_bounds hε hT t hVW hV hW).1)
  have hBound : (b : EReal) ≤ liminf (fun n => ((D (halfCubeMask hε.le hT).channel n : ℝ) : EReal)) atTop := by
    refine (le_liminf_iff).2 fun z hz => ?_
    obtain ⟨q, hzq, hq⟩ := exists_between hz
    have hqcoe : ((q.toReal : ℝ) : EReal) = q :=
      EReal.coe_toReal (ne_of_lt (hq.trans_le le_top)) (ne_of_gt (bot_le.trans_lt hzq))
    have hq' : q.toReal < b := by
      rw [← hqcoe] at hq
      exact EReal.coe_lt_coe_iff.1 hq
    obtain ⟨M, hM⟩ := eventually_atTop.1
      ((tendsto_order.1 (tendsto_halfCubeFixedEvenAdvantage hε hT t hVW hV hW)).1 _ hq')
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((tendsto_order.1 (tendsto_halfCubeFixedOddAdvantage hε hT t hVW hV hW)).1 _ hq')
    filter_upwards [eventually_ge_atTop (2 * max M N)] with n hn
    apply hzq.trans_le
    rw [← hqcoe]
    apply EReal.coe_le_coe_iff.2
    rcases Nat.even_or_odd n with he | ho
    · obtain ⟨m, hm⟩ := he
      have hl : M ≤ m := by omega
      have heq : 2 * m = n := by omega
      rw [← heq]
      exact (hM m hl).le.trans (halfCubeBlockAdvantage_le_D hε.le hT m V W)
    · obtain ⟨m, hm⟩ := ho
      have hl : N ≤ m := by omega
      have heq : 2 * m + 1 = n := by omega
      rw [← heq]
      exact (hN m hl).le.trans (halfCubeOddBlockAdvantage_le_D hε.le hT m V W)
  exact (EReal.coe_lt_coe_iff.2 hb).trans_le hBound

/-- Both assertions of the half-cube constant leakage proposition at positive privacy budget. -/
theorem halfCube_constantLeakage {ε : ℝ} (hε : 0 < ε) :
    (∀ T n : ℕ → ℕ, Tendsto T atTop atTop → Tendsto n atTop atTop →
      ∀ (hOdd : ∀ j, Odd (T j)), (∀ j, Even (n j)) →
      (((2 / Real.pi) * Real.arcsin (halfCubeKappa ε ^ 2 / (Real.pi - halfCubeKappa ε ^ 2)) : ℝ) : EReal) ≤
        liminf (fun j => ((D (halfCubeMask hε.le (hOdd j)).channel (n j) : ℝ) : EReal)) atTop) ∧
    (0 < (2 / Real.pi) * Real.arcsin (halfCubeKappa ε ^ 2 / (Real.pi - halfCubeKappa ε ^ 2))) ∧
    (∀ (T : ℕ) (hT : Odd T), 3 ≤ T →
      0 < liminf (fun n => ((D (halfCubeMask hε.le hT).channel n : ℝ) : EReal)) atTop) :=
  ⟨fun _ _ hT hn hOdd hEven => halfCube_liminf_joint_even hT hn hOdd hEven hε,
    halfCubeLimitLeakage_pos hε, fun _ hT h3 => halfCube_liminf_fixed_dimension hT h3 hε⟩

end Paper
