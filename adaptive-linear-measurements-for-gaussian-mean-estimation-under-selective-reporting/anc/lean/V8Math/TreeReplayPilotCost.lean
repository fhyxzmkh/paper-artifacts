import V8Math.TreeReplayMeanUpper
import V8Math.TreeReplayOverflow
import V8Math.SearchPass

open MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 300000

namespace V8.RealModel
noncomputable section
namespace TreeSearchParameters

variable (c : TreeSearchParameters)

theorem extraMeanCost_sum_uniform :
    ∃ D₀ : ℝ, 16384 ≤ D₀ ∧ ∀ c : TreeSearchParameters, D₀ ≤ c.divisor →
      1 ≤ c.t → (∑ j ∈ Finset.range (c.feedback+1), c.extraMeanCost j) ≤ 1/2 := by
  obtain ⟨D₀,hD₀,hs⟩ := Search.tree_error_sum_uniform (ζ := 1/4) (by norm_num)
  refine ⟨D₀,hD₀,?_⟩
  intro c hD ht
  have hsmall := hs c.divisor hD ht c.feedback (c.feedback+1)
  let internals := (Finset.range (c.feedback+1)).filter (fun j => treePowerAt c.t gamma c.blockPower j ≠ 0)
  let term := fun j : ℕ => (treeLevelNodes c.t gamma c.blockPower (j+1):ℝ)^6*
    Real.exp (-(1/256)*c.levelScore j)
  change (∑ j ∈ internals, term j) ≤ 1/4 at hsmall
  calc
    _ ≤ ∑ j ∈ Finset.range (c.feedback+1),
        if treePowerAt c.t gamma c.blockPower j ≠ 0 then 2*term j else 0 := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : j < c.depth
      · have hn := c.depth_min j hj
        rw [extraMeanCost,ite_eq_left hj,ite_eq_left hn]
        unfold term
        have hn0 : (1:ℝ) ≤ (treeLevelNodes c.t gamma c.blockPower (j+1):ℝ) := by
          exact_mod_cast (show 0 < treeLevelNodes c.t gamma c.blockPower (j+1) by
            unfold treeLevelNodes
            positivity)
        have hpow : (treeLevelNodes c.t gamma c.blockPower (j+1):ℝ) ≤
            (treeLevelNodes c.t gamma c.blockPower (j+1):ℝ)^6 := by
          simpa only [pow_one] using pow_le_pow_right₀ hn0 (by decide : 1 ≤ 6)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num))
          (Real.exp_pos _).le
      · rw [extraMeanCost,ite_eq_right hj]
        split <;> positivity
    _ = 2*(∑ j ∈ internals, term j) := by rw [← Finset.sum_filter,Finset.mul_sum]
    _ ≤ 1/2 := by linarith

def pilotAverage (pilot : Reports c.pilotCount) : ℝ := (∑ i, pilot i)/c.pilotCount

def fixedPilotReports (pilot : Reports c.pilotCount) (y : Reports c.searchCount) : Reports c.totalReports :=
  Fin.addCases y pilot

theorem fixedPilotReports_meas (pilot : Reports c.pilotCount) : Measurable (c.fixedPilotReports pilot) := by
  let h : Reports c.searchCount → c.seedPoint × Reports c.searchCount := fun y => (0,y)
  have hm : Measurable h := measurable_const.prodMk measurable_id
  exact measurable_snd.comp ((c.appendPilot_meas pilot).comp hm)

def searchNodeMembers (u : c.labelType) : Finset (Fin c.searchCount) :=
  treeForestMembers (treeCompleteBlockEmbedding c.searchCount c.blockPower) u.2

theorem fixedPilot_deviation (pilot : Reports c.pilotCount) (y : Reports c.searchCount)
    (u : c.labelType) :
    c.fullDeviation (c.fixedPilotReports pilot y) (c.labelIndex u) =
      |Search.centeredNode (c.searchNodeMembers u) (c.pilotAverage pilot) y| := by
  have hrow : rowRead (c.laterRows (c.labelIndex u)) (c.fixedPilotReports pilot y) =
      ∑ i ∈ c.searchNodeMembers u, y i := by
    unfold laterRows
    rw [Equiv.symm_apply_apply,treeForestRow_read,searchNodeMembers,treeForestMembers,Finset.sum_map]
    apply Finset.sum_congr rfl
    intro i _
    change Fin.addCases (motive := fun _ => ℝ) y pilot (Fin.castAdd c.pilotCount _) = _
    rw [Fin.addCases_left]
    rfl
  have hsz : c.nodeSize u.1.val = ((c.searchNodeMembers u).card:ℝ) := by
    rw [searchNodeMembers,treeForestMembers_card,nodeSize,Nat.cast_pow,Nat.cast_ofNat]
  rw [fullDeviation,Equiv.symm_apply_apply,hrow,hsz,Search.centeredNode,Finset.sum_sub_distrib,
    Finset.sum_const,nsmul_eq_mul]
  simp only [fixedPilotReports,Fin.addCases_right,pilotAverage]

theorem fullDeviation_meas (i : Fin c.labelCount) :
    Measurable (fun y : Reports c.totalReports => c.fullDeviation y i) := by
  have hr : Measurable (fun y : Reports c.totalReports => rowRead (c.laterRows i) y) := by
    unfold rowRead
    exact Finset.measurable_fun_sum _ (fun j _ => (measurable_pi_apply j).const_mul _)
  have hp : Measurable (fun y : Reports c.totalReports =>
      (∑ j : Fin c.pilotCount, y (Fin.natAdd c.searchCount j))/c.pilotCount) :=
    (Finset.measurable_fun_sum _ (fun j _ => measurable_pi_apply (Fin.natAdd c.searchCount j))).div_const _
  exact (continuous_id.abs.measurable : Measurable (fun x : ℝ => |x|)).comp
    (hr.sub (hp.const_mul (c.nodeSize (c.labelIndex.symm i).1.val)))

theorem fixedPilot_pass_bound {μ ε : ℝ} {P : Measure ℝ}
    (hp : InBand μ ε P) (he : ε ∈ Icc (0:ℝ) (1/2)) (ht : 1 ≤ c.t) (hD : 16384 ≤ c.divisor)
    (pilot : Reports c.pilotCount) (hgood : |c.pilotAverage pilot-(∫ x, x ∂P)| ≤ 1/(16*c.t))
    (u : c.labelType) :
    ((copies P c.searchCount).map (c.fixedPilotReports pilot)).real
      {y | c.t/2 < c.fullDeviation y (c.labelIndex u)} ≤
      2*Real.exp (-(1/256)*c.levelScore u.1.val) := by
  let s := c.searchNodeMembers u
  have hs : s.card = (2:ℕ)^treePowerAt c.t gamma c.blockPower u.1.val := treeForestMembers_card _ _
  have hc : 0 < s.card := by rw [hs]; positivity
  have hcard : (s.card:ℝ) ≤ c.t^2 := by
    rw [hs,Nat.cast_pow,Nat.cast_ofNat]
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (treePowerAt_le c.t gamma c.blockPower u.1.val)).trans
      (treeInitialPower_size_le c.feedback ht (by linarith))
  have hmeas : MeasurableSet {y : Reports c.totalReports | c.t/2 < c.fullDeviation y (c.labelIndex u)} :=
    measurableSet_lt measurable_const (c.fullDeviation_meas (c.labelIndex u))
  rw [Measure.real_def,Measure.map_apply (c.fixedPilotReports_meas pilot) hmeas]
  change (copies P c.searchCount).real
    {y | c.t/2 < c.fullDeviation (c.fixedPilotReports pilot y) (c.labelIndex u)} ≤ _
  simp_rw [c.fixedPilot_deviation pilot]
  have h := Search.node_pass_probability hp he (show 0 < c.t by linarith) hc hcard hgood
  have heq : -(c.t^2)/(256*(s.card:ℝ)) = -(1/256)*c.levelScore u.1.val := by
    rw [hs,Nat.cast_pow,Nat.cast_ofNat,levelScore,treeNodeScale]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [heq] at h
  exact h

theorem fixedPilot_good_cost_mean {μ ε : ℝ} {P : Measure ℝ}
    (hp : InBand μ ε P) (he : ε ∈ Icc (0:ℝ) (1/2)) (ht : 1 ≤ c.t) (hD : 16384 ≤ c.divisor)
    (pilot : Reports c.pilotCount) (hgood : |c.pilotAverage pilot-(∫ x, x ∂P)| ≤ 1/(16*c.t))
    (hextra : (∑ j ∈ Finset.range (c.feedback+1), c.extraMeanCost j) ≤ 1/2)
    (b : Fin c.blocks) :
    (∫ w : c.seedPoint × Reports c.searchCount,
      (c.blockCost (c.appendPilot pilot w) b:ℝ) ∂(uniformSample c.labelCount).prod
        (copies P c.searchCount)) ≤ 3 := by
  let _ := hp.1
  let m := (copies P c.searchCount).map (c.fixedPilotReports pilot)
  have : IsProbabilityMeasure m :=
    (Measure.isProbabilityMeasure_map_iff (c.fixedPilotReports_meas pilot).aemeasurable).mpr inferInstance
  have hP : MeasurePreserving (c.fixedPilotReports pilot) (copies P c.searchCount) m :=
    ⟨c.fixedPilotReports_meas pilot,rfl⟩
  have hmap : MeasurePreserving (c.appendPilot pilot)
      ((uniformSample c.labelCount).prod (copies P c.searchCount)) ((uniformSample c.labelCount).prod m) :=
    (MeasurePreserving.id (uniformSample c.labelCount)).prod hP
  have hm : Measurable (fun w : c.actualInput => (c.blockCost w b:ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (c.blockCost_meas b)
  have hh := integral_map (μ := (uniformSample c.labelCount).prod (copies P c.searchCount))
    hmap.measurable.aemeasurable
    (f := fun w : c.actualInput => (c.blockCost w b:ℝ)) hm.aestronglyMeasurable
  rw [hmap.map_eq] at hh
  rw [← hh]
  exact c.blockCost_mean_bound m ht hD b
    (fun j _ i => c.fixedPilot_pass_bound hp he ht hD pilot hgood ⟨j.castSucc,(b,i)⟩) hextra

theorem goodPilot_abort_probability {μ ε : ℝ} {P : Measure ℝ}
    (hp : InBand μ ε P) (he : ε ∈ Icc (0:ℝ) (1/2)) (ht : 1 ≤ c.t) (hD : 16384 ≤ c.divisor)
    (hB : 0 < c.blocks) (pilot : Reports c.pilotCount)
    (hgood : |c.pilotAverage pilot-(∫ x, x ∂P)| ≤ 1/(16*c.t))
    (hextra : (∑ j ∈ Finset.range (c.feedback+1), c.extraMeanCost j) ≤ 1/2) :
    let ν := (uniformSample c.labelCount).prod (copies P c.searchCount)
    ν.real {w | (c.actualState (c.feedback+1) (c.appendPilot pilot w)).stopped = true} ≤
      (4*(c.blockSize:ℝ)^2)/(9*c.blocks) := by
  let _ := hp.1
  exact c.fixedPilot_abort_probability P ht hD hB pilot
    (c.fixedPilot_good_cost_mean hp he ht hD pilot hgood hextra)

end TreeSearchParameters
end
end V8.RealModel

