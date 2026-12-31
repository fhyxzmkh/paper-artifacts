import V8Math.TreeReplayCostMean
import V8Math.TreeReplayCostBound
import V8Math.TreeSummability
import V8Math.TreeOverflow

open MeasureTheory ProbabilityTheory Set
set_option autoImplicit false
set_option maxHeartbeats 300000

namespace V8.RealModel
noncomputable section
namespace TreeSearchParameters

variable (c : TreeSearchParameters)

theorem blockLevelMean_meas (b : Fin c.blocks) (j : Fin (c.feedback+1)) : Measurable
    (fun y : Reports c.totalReports => c.blockLevelMean y b j) := by
  unfold blockLevelMean Search.visitProbability
  exact Finset.measurable_fun_sum _ (fun _ _ =>
    Finset.measurable_fun_prod _ (fun i _ => c.fullProbability_meas i))

theorem blockLevelMean_mem (y : Reports c.totalReports) (b : Fin c.blocks) (j : Fin (c.feedback+1)) :
    c.blockLevelMean y b j ∈ Icc (0:ℝ) (treeLevelNodes c.t gamma c.blockPower j.val) := by
  have h (i : Fin (treeLevelNodes c.t gamma c.blockPower j.val)) :=
    Search.visitProbability_mem (c.fullPath ⟨j,(b,i)⟩) (fun k =>
      ⟨(c.fullProbability_range y k).1.le,(c.fullProbability_range y k).2⟩)
  unfold blockLevelMean
  refine ⟨Finset.sum_nonneg fun i _ => (h i).1,?_⟩
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).2)

theorem blockLevelMean_integrable (μ : Measure (Reports c.totalReports)) [IsProbabilityMeasure μ]
    (b : Fin c.blocks) (j : Fin (c.feedback+1)) :
    Integrable (fun y => c.blockLevelMean y b j) μ :=
  (memLp_of_bounded (ae_of_all μ (fun y => c.blockLevelMean_mem y b j))
    (c.blockLevelMean_meas b j).aestronglyMeasurable 1).integrable le_rfl

def levelScore (j : ℕ) : ℝ := treeNodeScale c.t (treePowerAt c.t gamma c.blockPower j)

def extraMeanCost (j : ℕ) : ℝ :=
  if j < c.depth then 2*(treeLevelNodes c.t gamma c.blockPower (j+1):ℝ)*
    Real.exp (-(1/256)*c.levelScore j) else 0

def averagedLevel (μ : Measure (Reports c.totalReports)) (b : Fin c.blocks) (j : ℕ) : ℝ :=
  if h : j ≤ c.depth then
    ∫ y, c.blockLevelMean y b ⟨j,Nat.lt_succ_of_le (h.trans c.depth_le)⟩ ∂μ
  else 0

theorem averagedLevel_nonneg (μ : Measure (Reports c.totalReports)) (b : Fin c.blocks) (j : ℕ) :
    0 ≤ c.averagedLevel μ b j := by
  unfold averagedLevel
  split
  · exact integral_nonneg (fun y => (c.blockLevelMean_mem y b _).1)
  · rfl

theorem averagedLevel_zero (μ : Measure (Reports c.totalReports)) [IsProbabilityMeasure μ]
    (b : Fin c.blocks) : c.averagedLevel μ b 0 = 1 := by
  unfold averagedLevel
  rw [dite_eq_left (Nat.zero_le c.depth)]
  have h (y : Reports c.totalReports) : c.blockLevelMean y b 0 = 1 := by
    rw [← c.blockLevelCost_coin_mean y b 0 (Nat.zero_le c.depth)]
    simp only [c.blockLevelCost_root,Nat.cast_one,integral_const,probReal_univ,smul_eq_mul,mul_one]
  change (∫ y, c.blockLevelMean y b 0 ∂μ) = 1
  simp only [h,integral_const,probReal_univ,smul_eq_mul,mul_one]

theorem averagedLevel_step (μ : Measure (Reports c.totalReports)) [IsProbabilityMeasure μ]
    (b : Fin c.blocks) (j : ℕ)
    (hpass : ∀ j : Fin c.feedback, j.val < c.depth →
      ∀ i : Fin (treeLevelNodes c.t gamma c.blockPower j.val),
      μ.real {y | c.t/2 < c.fullDeviation y (c.labelIndex ⟨j.castSucc,(b,i)⟩)} ≤
        2*Real.exp (-(1/256)*c.levelScore j.val)) :
    c.averagedLevel μ b (j+1) ≤ c.averagedLevel μ b j/2 + c.extraMeanCost j := by
  by_cases h : j < c.depth
  · let d : Fin c.feedback := ⟨j,h.trans_le c.depth_le⟩
    let L := Fin (treeLevelNodes c.t gamma c.blockPower j)
    let g := (2:ℝ)^treeSplitPower c.t gamma (treePowerAt c.t gamma c.blockPower j)
    let E := fun i : L => {y : Reports c.totalReports |
      c.t/2 < c.fullDeviation y (c.labelIndex ⟨d.castSucc,(b,i)⟩)}
    have hE (i : L) : MeasurableSet (E i) := by
      let idx := c.labelIndex ⟨d.castSucc,(b,i)⟩
      have hr : Measurable (fun y : Reports c.totalReports => rowRead (c.laterRows idx) y) := by
        unfold rowRead
        exact Finset.measurable_fun_sum _ (fun k _ => (measurable_pi_apply k).const_mul _)
      have hp : Measurable (fun y : Reports c.totalReports =>
          (∑ k : Fin c.pilotCount, y (Fin.natAdd c.searchCount k))/c.pilotCount) :=
        (Finset.measurable_fun_sum _ (fun k _ => measurable_pi_apply (Fin.natAdd c.searchCount k))).div_const _
      have hd : Measurable (fun y : Reports c.totalReports => c.fullDeviation y idx) :=
        (continuous_id.abs.measurable : Measurable (fun x : ℝ => |x|)).comp
          (hr.sub (hp.const_mul (c.nodeSize (c.labelIndex.symm idx).1.val)))
      exact measurableSet_lt measurable_const hd
    have hpoint (y : Reports c.totalReports) :
        c.blockLevelMean y b d.succ ≤ c.blockLevelMean y b d.castSucc/2+
          ∑ i : L, (E i).indicator (fun _ => g) y := by
      have he (i : L) : (E i).indicator (fun _ => g) y =
          if c.t/2 < c.fullDeviation y (c.labelIndex ⟨d.castSucc,(b,i)⟩) then g else 0 := rfl
      simpa only [he] using c.blockLevelMean_next_le y b d
    have hi (i : L) : Integrable ((E i).indicator (fun _ => g)) μ :=
      (integrable_const _).indicator (hE i)
    have hm := integral_mono (c.blockLevelMean_integrable μ b d.succ)
      (((c.blockLevelMean_integrable μ b d.castSucc).div_const 2).add
        (integrable_finsetSum _ (fun i _ => hi i))) hpoint
    change (∫ y, c.blockLevelMean y b d.succ ∂μ) ≤
      (∫ y, c.blockLevelMean y b d.castSucc/2+∑ i : L, (E i).indicator (fun _ => g) y ∂μ) at hm
    rw [integral_add ((c.blockLevelMean_integrable μ b d.castSucc).div_const 2)
      (integrable_finsetSum _ (fun i _ => hi i)),integral_div,
      integral_finsetSum _ (fun i _ => hi i)] at hm
    have hs : (∑ i : L, ∫ y, (E i).indicator (fun _ => g) y ∂μ) ≤ c.extraMeanCost j := by
      have hm' (i : L) :
          (∫ y, (E i).indicator (fun _ => g) y ∂μ) ≤ 2*Real.exp (-(1/256)*c.levelScore j)*g := by
        rw [integral_indicator (hE i),setIntegral_const,smul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hpass d h i) (by dsimp [g]; positivity)
      apply (Finset.sum_le_sum (fun i _ => hm' i)).trans
      simp only [extraMeanCost,ite_eq_left h,Finset.sum_const,Finset.card_univ,
        nsmul_eq_mul]
      rw [treeLevelNodes_next,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      dsimp [g,L]
      rw [Fintype.card_fin]
      exact le_of_eq (by ring)
    unfold averagedLevel
    rw [dite_eq_left (Nat.succ_le_of_lt h),dite_eq_left h.le]
    change (∫ y, c.blockLevelMean y b d.succ ∂μ) ≤
      (∫ y, c.blockLevelMean y b d.castSucc ∂μ)/2 + c.extraMeanCost j
    exact hm.trans (add_le_add le_rfl hs)
  · unfold averagedLevel extraMeanCost
    rw [dite_eq_right (show ¬j+1 ≤ c.depth by omega),ite_eq_right h]
    exact add_nonneg (div_nonneg (c.averagedLevel_nonneg μ b j) (by norm_num)) le_rfl

theorem blockCost_mean_bound (μ : Measure (Reports c.totalReports)) [IsProbabilityMeasure μ]
    (ht : 1 ≤ c.t) (hD : 16384 ≤ c.divisor) (b : Fin c.blocks)
    (hpass : ∀ j : Fin c.feedback, j.val < c.depth →
      ∀ i : Fin (treeLevelNodes c.t gamma c.blockPower j.val),
      μ.real {y | c.t/2 < c.fullDeviation y (c.labelIndex ⟨j.castSucc,(b,i)⟩)} ≤
        2*Real.exp (-(1/256)*c.levelScore j.val))
    (hextra : (∑ j ∈ Finset.range (c.feedback+1), c.extraMeanCost j) ≤ 1/2) :
    (∫ w : c.actualInput, (c.blockCost w b:ℝ) ∂(uniformSample c.labelCount).prod μ) ≤ 3 := by
  let ν := (uniformSample c.labelCount).prod μ
  have hmeas : Measurable (fun w : c.actualInput => (c.blockCost w b:ℝ)) :=
    (measurable_of_countable (fun k : ℕ => (k:ℝ))).comp (c.blockCost_meas b)
  have hb : ∀ᵐ w : c.actualInput ∂ν, (c.blockCost w b:ℝ) ∈ Icc (0:ℝ) (2*(c.blockSize:ℝ)) := by
    apply ae_of_all
    intro w
    exact ⟨Nat.cast_nonneg _,by exact_mod_cast c.blockCost_le ht hD w b⟩
  have hi := (memLp_of_bounded hb hmeas.aestronglyMeasurable 1).integrable le_rfl
  rw [integral_prod_symm _ hi]
  have he (y : Reports c.totalReports) :
      (∫ s : c.seedPoint, (c.blockCost (s,y) b:ℝ) ∂uniformSample c.labelCount) =
        ∑ j : Fin (c.feedback+1), if j.val ≤ c.depth then c.blockLevelMean y b j else 0 := by
    have hmeas' (j : Fin (c.feedback+1)) :
        Measurable (fun s : c.seedPoint => (c.blockLevelCost (s,y) b j:ℝ)) := by
      have hm : Measurable (fun s : c.seedPoint => c.blockLevelCost (s,y) b j) := by
        unfold blockLevelCost
        by_cases hj : j.val ≤ c.depth
        · simp only [ite_eq_left hj]
          refine Finset.measurable_fun_sum _ (fun i _ => ?_)
          have hW : Measurable (fun s : c.seedPoint => c.fullWeight (s,y) ⟨j,(b,i)⟩) :=
            (c.fullWeight_meas ⟨j,(b,i)⟩).comp (measurable_id.prodMk measurable_const)
          exact Measurable.ite ((measurableSet_eq_fun hW
            (measurable_const : Measurable (fun _ : c.seedPoint => (0:ℝ)))).compl)
            measurable_const measurable_const
        · simp only [ite_eq_right hj]
          exact measurable_const
      exact (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp hm
    have hint (j : Fin (c.feedback+1)) :
        Integrable (fun s : c.seedPoint => (c.blockLevelCost (s,y) b j:ℝ)) (uniformSample c.labelCount) := by
      have hh : ∀ᵐ s : c.seedPoint ∂uniformSample c.labelCount,
          (c.blockLevelCost (s,y) b j:ℝ) ∈ Icc (0:ℝ) (2*(c.blockSize:ℝ)) := by
        apply ae_of_all
        intro s
        refine ⟨Nat.cast_nonneg _,?_⟩
        have hle : c.blockLevelCost (s,y) b j ≤ c.blockCost (s,y) b :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        exact_mod_cast hle.trans (c.blockCost_le ht hD (s,y) b)
      exact (memLp_of_bounded hh (hmeas' j).aestronglyMeasurable 1).integrable le_rfl
    unfold blockCost
    simp_rw [Nat.cast_sum]
    rw [integral_finsetSum _ (fun j _ => hint j)]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j.val ≤ c.depth
    · rw [ite_eq_left hj,c.blockLevelCost_coin_mean y b j hj]
    · simp only [blockLevelCost,ite_eq_right hj,Nat.cast_zero,integral_zero]
  simp_rw [he]
  have hj (j : Fin (c.feedback+1)) : Integrable (fun y =>
      if j.val ≤ c.depth then c.blockLevelMean y b j else 0) μ := by
    by_cases hj : j.val ≤ c.depth
    · simpa only [ite_eq_left hj] using c.blockLevelMean_integrable μ b j
    · simpa only [ite_eq_right hj] using (integrable_const (μ := μ) (0:ℝ))
  rw [integral_finsetSum _ (fun j _ => hj j)]
  have hterm (j : Fin (c.feedback+1)) :
      (∫ y, (if j.val ≤ c.depth then c.blockLevelMean y b j else 0) ∂μ) =
        c.averagedLevel μ b j.val := by
    by_cases hj : j.val ≤ c.depth
    · simp only [ite_eq_left hj,averagedLevel,dite_eq_left hj]
    · simp only [ite_eq_right hj,averagedLevel,dite_eq_right hj,integral_zero]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range]
  have hh := Search.cumulative_level_cost (c.averagedLevel_nonneg μ b)
    (fun j => c.averagedLevel_step μ b j hpass) (c.feedback+1)
  rw [c.averagedLevel_zero μ b] at hh
  linarith

end TreeSearchParameters
end
end V8.RealModel

