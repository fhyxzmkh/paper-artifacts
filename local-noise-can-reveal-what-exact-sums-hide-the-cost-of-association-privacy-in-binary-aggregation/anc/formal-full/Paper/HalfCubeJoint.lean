import Paper.HalfCubePairsExperiment
import Paper.HalfCubeNormalForm
import Paper.HalfCubeBlocks
import Mathlib.Topology.Instances.EReal.Lemmas

open Filter Topology MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace Paper

variable {T m : ℕ}

noncomputable def halfCubeBlockAdvantage {ε : ℝ} (hε : 0 ≤ ε) (hT : Odd T)
    (m : ℕ) (V W : Finset (Fin T)) : ℝ :=
  acceptance (releaseMass (halfCubeMask hε hT).channel (blockPopulationA m T)) (blockOppositeEvent V W) -
  acceptance (releaseMass (halfCubeMask hε hT).channel (blockPopulationB m W)) (blockOppositeEvent V W)

theorem halfCubeBlockAdvantage_le_D {ε : ℝ} (hε : 0 ≤ ε) (hT : Odd T)
    (m : ℕ) (V W : Finset (Fin T)) :
    halfCubeBlockAdvantage hε hT m V W ≤ D (halfCubeMask hε hT).channel (2 * m) :=
  blockOppositeEvent_advantage_le_D _ m V W

theorem halfCubeBlockAdvantage_eq_quadrants {ε : ℝ} (hε : 0 ≤ ε) (hT : Odd T)
    (hm : 0 < m) {V W : Finset (Fin T)} (hVW : Disjoint V W)
    (hV : 0 < V.card) (hW : 0 < W.card) :
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      finiteProductProbability m (halfCubePairWeight hε hT) (halfCubeBlockPair V W)
        (halfCubePairWeight_nonneg hε hT) (halfCubePairWeight_sum hε hT)
    halfCubeBlockAdvantage hε hT m V W =
      (μ (halfCubeQuadrantEvent 1)).toReal - (μ (halfCubeQuadrantEvent (-1))).toReal := by
  classical
  dsimp only
  rw [halfCubePopulationA_paired_quadrant hε hT hm hV hW 1,
    halfCubePopulationA_paired_quadrant hε hT hm hV hW (-1)]
  let q := halfCubeMask hε hT
  change expect q.channel (blockPopulationA m T) (blockOppositeEvent V W) -
    expect q.channel (blockPopulationB m W) (blockOppositeEvent V W) = _
  rw [expect_eq_sum_outputWeight, expect_eq_sum_outputWeight]
  simp only [blockOppositeEvent, ← aggregateBlockSum_eq_countBlockSignSum, one_mul]
  let f := fun z : ℝ × ℝ => if z.1 * z.2 < 0 then (1 : ℝ) else 0
  change (∑ y, outputWeight q.channel (blockPopulationA m T) y *
    f (aggregateBlockSum V y, aggregateBlockSum W y)) -
    (∑ y, outputWeight q.channel (blockPopulationB m W) y *
      f (aggregateBlockSum V y, aggregateBlockSum W y)) = _
  rw [blockPopulation_reflected_law q m hVW]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  simp [f, q, mul_neg]

theorem tendsto_halfCubeBlockAdvantage {D m : ℕ → ℕ}
    (hD : Tendsto D atTop atTop) (hm : Tendsto m atTop atTop)
    (hOdd : ∀ j, Odd (D j)) (t : ∀ j, Fin (D j)) {ε : ℝ} (hε : 0 ≤ ε)
    (V W : ∀ j, Finset (Fin (D j))) (hVW : ∀ j, Disjoint (V j) (W j))
    (hV : ∀ j, 0 < (V j).card) (hW : ∀ j, 0 < (W j).card)
    (hVlimit : Tendsto (fun j => ((V j).card : ℝ) / (D j : ℝ)) atTop (𝓝 (1 / 2)))
    (hWlimit : Tendsto (fun j => ((W j).card : ℝ) / (D j : ℝ)) atTop (𝓝 (1 / 2))) :
    Tendsto (fun j => halfCubeBlockAdvantage hε (hOdd j) (m j) (V j) (W j))
      atTop (𝓝 (2 / Real.pi * Real.arcsin (halfCubeLimitCorrelation ε))) := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := halfCubeLimitGaussian ε
  have hμ := tendsto_halfCubeBlockPairProbability hD hm hOdd t hε V W hVW hV hW hVlimit hWlimit
  have hp := (ENNReal.continuousAt_toReal (measure_ne_top μ (halfCubeQuadrantEvent 1))).tendsto.comp
    (tendsto_halfCubeQuadrantEvent hε one_ne_zero hμ)
  have hn := (ENNReal.continuousAt_toReal (measure_ne_top μ (halfCubeQuadrantEvent (-1)))).tendsto.comp
    (tendsto_halfCubeQuadrantEvent hε (by norm_num : (-1 : ℝ) ≠ 0) hμ)
  have h := hp.sub hn
  rw [halfCubeLimitGaussian_arcsin_difference ε hε] at h
  refine h.congr' ((hm.eventually (eventually_gt_atTop 0)).mono fun j hj => ?_)
  symm
  exact halfCubeBlockAdvantage_eq_quadrants hε (hOdd j) hj (hVW j) (hV j) (hW j)

theorem halfCubeLimitCorrelation_closed_form (ε : ℝ) (hε : 0 ≤ ε) :
    halfCubeLimitCorrelation ε = halfCubeKappa ε ^ 2 / (Real.pi - halfCubeKappa ε ^ 2) := by
  have hκ0 := halfCubeKappa_nonneg hε
  have hκ1 := halfCubeKappa_lt_one ε
  have hp : 0 < Real.pi - halfCubeKappa ε ^ 2 := by
    nlinarith [Real.pi_gt_three, mul_nonneg hκ0 (sub_nonneg.mpr hκ1.le)]
  have hden : 0 < 1 - halfCubeKappa ε ^ 2 / Real.pi := by
    exact sub_pos.mpr ((div_lt_iff₀ Real.pi_pos).2 (by linarith))
  unfold halfCubeLimitCorrelation
  field_simp

theorem halfCubeLimitLeakage_pos {ε : ℝ} (hε : 0 < ε) :
    0 < (2 / Real.pi) * Real.arcsin (halfCubeKappa ε ^ 2 / (Real.pi - halfCubeKappa ε ^ 2)) := by
  have hκ0 : 0 < halfCubeKappa ε := div_pos
    (sub_pos.2 (Real.one_lt_exp_iff.2 hε)) (by positivity)
  have hκ1 := halfCubeKappa_lt_one ε
  have hp : 0 < Real.pi - halfCubeKappa ε ^ 2 := by
    nlinarith [Real.pi_gt_three, mul_nonneg hκ0.le (sub_nonneg.mpr hκ1.le)]
  exact mul_pos (div_pos (by norm_num) Real.pi_pos)
    (Real.arcsin_pos.2 (div_pos (pow_pos hκ0 _) hp))

/-- The half-cube release has the manuscript's positive joint even-sample leakage lower bound. -/
theorem halfCube_liminf_joint_even {T n : ℕ → ℕ} (hT : Tendsto T atTop atTop)
    (hn : Tendsto n atTop atTop) (hOdd : ∀ j, Odd (T j)) (hEven : ∀ j, Even (n j))
    {ε : ℝ} (hε : 0 < ε) :
    (((2 / Real.pi) * Real.arcsin (halfCubeKappa ε ^ 2 / (Real.pi - halfCubeKappa ε ^ 2)) : ℝ) : EReal) ≤
      liminf (fun j => ((D (halfCubeMask hε.le (hOdd j)).channel (n j) : ℝ) : EReal)) atTop := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hT.eventually (eventually_ge_atTop 3))
  let TT := fun j => T (j + N)
  let mm := fun j => n (j + N) / 2
  have hshift : Tendsto (fun j : ℕ => j + N) atTop atTop := by
    refine tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun j hj => ?_
    omega
  have hTT : Tendsto TT atTop atTop := hT.comp hshift
  have hmm : Tendsto mm atTop atTop := by
    refine tendsto_atTop.2 fun b => ((hn.comp hshift).eventually (eventually_ge_atTop (2 * b))).mono
      fun j hj => ?_
    change b ≤ n (j + N) / 2
    change 2 * b ≤ n (j + N) at hj
    omega
  have hTT3 (j : ℕ) : 3 ≤ TT j := hN _ (by omega)
  let t (j : ℕ) : Fin (TT j) := ⟨0, by have h := hTT3 j; omega⟩
  have hOdd' : ∀ j, Odd (TT j) := fun j => hOdd (j + N)
  have hE (j : ℕ) : 2 * (n j / 2) = n j := by
    obtain ⟨m, hm⟩ := hEven j
    omega
  let V := fun j => halfCubeFirstBlock (TT j)
  let W := fun j => halfCubeSecondBlock (TT j)
  obtain ⟨hV, hW⟩ := halfCubeBlocks_ratio_tendsto hTT hOdd'
  have hAdv := tendsto_halfCubeBlockAdvantage hTT hmm hOdd' t hε.le V W
    (fun j => halfCubeBlocks_disjoint (TT j)) (fun j => (halfCubeBlocks_card_pos (hTT3 j)).1)
    (fun j => (halfCubeBlocks_card_pos (hTT3 j)).2) hV hW
  rw [halfCubeLimitCorrelation_closed_form ε hε.le] at hAdv
  refine (le_liminf_iff).2 fun w hw => ?_
  obtain ⟨r, hwr, hr⟩ := exists_between hw
  have hcoe : ((r.toReal : ℝ) : EReal) = r :=
    EReal.coe_toReal (ne_of_lt (hr.trans_le le_top)) (ne_of_gt (bot_le.trans_lt hwr))
  have hr' : r.toReal < (2 / Real.pi) *
      Real.arcsin (halfCubeKappa ε ^ 2 / (Real.pi - halfCubeKappa ε ^ 2)) := by
    rw [← hcoe] at hr
    exact EReal.coe_lt_coe_iff.1 hr
  obtain ⟨J, hJ⟩ := eventually_atTop.1 ((tendsto_order.1 hAdv).1 _ hr')
  filter_upwards [eventually_ge_atTop (J + N)] with j hj
  let k := j - N
  have hkj : k + N = j := by unfold k; omega
  have hk : J ≤ k := by unfold k; omega
  apply hwr.trans_le
  rw [← hcoe]
  apply EReal.coe_le_coe_iff.2
  have hh := (hJ k hk).le.trans (halfCubeBlockAdvantage_le_D hε.le (hOdd' k) (mm k) (V k) (W k))
  refine hh.trans_eq ?_
  change D (halfCubeMask hε.le (hOdd (k + N))).channel (2 * (n (k + N) / 2)) =
    D (halfCubeMask hε.le (hOdd j)).channel (n j)
  exact (congrArg (fun i => D (halfCubeMask hε.le (hOdd i)).channel (2 * (n i / 2))) hkj).trans
    (congrArg (D (halfCubeMask hε.le (hOdd j)).channel) (hE j))

end Paper
