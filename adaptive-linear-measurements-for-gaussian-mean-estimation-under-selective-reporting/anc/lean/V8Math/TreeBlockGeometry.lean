import V8Math.TreeReplayPlan
import V8Math.TreeBlockGlobal
import V8Math.TreeShortage

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 900000

namespace V8.RealModel
noncomputable section
namespace TreeSearchParameters

attribute [local instance] Classical.propDecidable

variable (c : TreeSearchParameters)

abbrev blockNode (j : ℕ) := Fin (treeLevelNodes c.t gamma c.blockPower j)

abbrev blockLabel := (j : Fin c.depth) × c.blockNode j.val

abbrev blockCoinCount := Fintype.card c.blockLabel

def blockLabelIndex : c.blockLabel ≃ Fin c.blockCoinCount := Fintype.equivFin _

def blockAncestor (j : ℕ) (i : Fin c.blockSize) : c.blockNode j :=
  ((treeBlockPartition c.t gamma c.blockPower j).symm i).1

def blockProjection : TreeForestLeaf c.blockPower 1 ↪ Fin c.blockSize :=
  ⟨Prod.snd,fun _ _ h => Prod.ext (Subsingleton.elim _ _) h⟩

def blockMembers (j : ℕ) (u : c.blockNode j) : Finset (Fin c.blockSize) :=
  treeForestMembers c.blockProjection (show TreeForestNode c.t gamma c.blockPower 1 j from (0,u))

theorem blockMembers_card (j : ℕ) (u : c.blockNode j) :
    (c.blockMembers j u).card = 2^treePowerAt c.t gamma c.blockPower j :=
  treeForestMembers_card c.blockProjection _

theorem mem_blockAncestor (i : Fin c.blockSize) (j : ℕ) : i ∈ c.blockMembers j (c.blockAncestor j i) := by
  have h := treeForestMembers_iff (t:=c.t) (γ:=gamma) (j:=j)
    c.blockProjection (0,c.blockAncestor j i) (0,i)
  apply h.mpr
  rfl

def branchCount (j : ℕ) : ℕ := 2^treeSplitPower c.t gamma (treePowerAt c.t gamma c.blockPower j)

theorem branchCount_pos (j : ℕ) : 0 < c.branchCount j := pow_pos (by decide) _

theorem branchCount_product (j : ℕ) :
    (∏ k ∈ Finset.range j, (c.branchCount k:ℝ)) = (treeLevelNodes c.t gamma c.blockPower j:ℝ) := by
  induction j with
  | zero => simp [treeLevelNodes,treePowerAt]
  | succ j ih =>
    rw [Finset.prod_range_succ,ih]
    exact_mod_cast (treeLevelNodes_next c.t gamma c.blockPower j).symm

theorem blockSize_le (ht : 1 ≤ c.t) (hD : 1 ≤ c.divisor) : (c.blockSize:ℝ) ≤ c.t^2 := by
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using treeInitialPower_size_le c.feedback ht hD

theorem branchCount_internal_le (ht : 1 ≤ c.t) (hD : 16384 ≤ c.divisor) {j : ℕ} (hj : j < c.depth) :
    2 ≤ c.branchCount j := by
  have hp := c.depth_min j hj
  have hA : c.blockPower ≠ 0 := by
    intro hz
    exact hp (le_antisymm ((treePowerAt_le c.t gamma c.blockPower j).trans hz.le) (Nat.zero_le _))
  have hD0 : 0 < c.divisor := by linarith
  have hb := (treeInitialPower_bounds c.feedback c.t c.divisor).1
  have hpow : 1 < (2:ℝ)^c.blockPower := one_lt_pow₀ (by norm_num) hA
  have hs : (2:ℝ)^c.blockPower ≤ roundWeight c.feedback c.t/c.divisor :=
    (le_max_iff.mp hb).resolve_left hpow.not_ge
  have hd := zero_lt_one.trans_le (depthAt_one c.feedback ht)
  rw [roundWeight,div_div,le_div_iff₀ (mul_pos hd hD0)] at hs
  have hsca : c.divisor ≤ treeNodeScale c.t c.blockPower := by
    unfold treeNodeScale
    rw [le_div_iff₀ (by positivity)]
    exact (le_mul_of_one_le_right (by positivity) (depthAt_one c.feedback ht)).trans
      (by simpa only [mul_comm,mul_assoc,mul_left_comm] using hs)
  have hsc := hsca.trans (treeNodeScale_antitone c.t
    (treePowerAt_le c.t gamma c.blockPower j))
  have hγ : (1:ℝ) ≤ gamma*treeNodeScale c.t (treePowerAt c.t gamma c.blockPower j) := by
    have hγ0 : 0 ≤ gamma := by norm_num [gamma]
    exact (show 1 ≤ gamma*c.divisor by norm_num [gamma]; linarith).trans
      (mul_le_mul_of_nonneg_left hsc hγ0)
  have hsplit := treeSplitPower_pos (Nat.pos_of_ne_zero hp) hγ
  exact (show (2:ℕ)^1 ≤ c.branchCount j from pow_le_pow_right₀ (by decide)
    (Nat.succ_le_of_lt hsplit))

def blockFailed (pilot : ℝ) (j : ℕ) (u : c.blockNode j) : Set (Reports c.blockSize) :=
  {y | |Search.centeredNode (c.blockMembers j u) pilot y| ≤ c.t/2}

theorem blockFailed_meas (pilot : ℝ) (j : ℕ) (u : c.blockNode j) :
    MeasurableSet (c.blockFailed pilot j u) := by
  have hm : Measurable (Search.centeredNode (c.blockMembers j u) pilot) :=
    Finset.measurable_fun_sum _ (fun i _ =>
      (show Measurable (fun y : Reports c.blockSize => y i) from measurable_pi_apply i).sub_const pilot)
  exact measurableSet_le (continuous_abs.measurable.comp hm) measurable_const

def blockNodePass (pilot : ℝ) (y : Reports c.blockSize) (j : ℕ) (v : c.blockNode j) : Bool :=
  decide (y ∉ c.blockFailed pilot j v)

def blockProbAt (pilot : ℝ) (y : Reports c.blockSize) (u : c.blockLabel) : ℝ :=
  Search.branchProbability (c.branchCount u.1) (c.blockNodePass pilot y u.1 u.2)

def blockProb (pilot : ℝ) (y : Reports c.blockSize) (u : Fin c.blockCoinCount) : ℝ :=
  c.blockProbAt pilot y (c.blockLabelIndex.symm u)

theorem blockProb_mem (pilot : ℝ) (y : Reports c.blockSize) (u : Fin c.blockCoinCount) :
    c.blockProb pilot y u ∈ Ioc (0:ℝ) 1 := Search.branchProbability_mem (c.branchCount_pos _) _

theorem blockProb_meas (pilot : ℝ) (u : Fin c.blockCoinCount) :
    Measurable (fun y => c.blockProb pilot y u) := by
  let j := (c.blockLabelIndex.symm u).1
  let v := (c.blockLabelIndex.symm u).2
  have he : (fun y => c.blockProb pilot y u) = fun y =>
      if y ∈ c.blockFailed pilot j v then 1/(2*(c.branchCount j:ℝ)) else 1 := by
    funext y
    by_cases hy : y ∈ c.blockFailed pilot j v <;>
      simp [blockProb,blockProbAt,blockNodePass,Search.branchProbability,j,v,hy]
  rw [he]
  exact measurable_const.ite (c.blockFailed_meas pilot j v) measurable_const

def blockPathEmbedding (i : Fin c.blockSize) : Fin c.depth ↪ Fin c.blockCoinCount :=
  ⟨fun j => c.blockLabelIndex ⟨j,c.blockAncestor j i⟩,fun _ _ h =>
    congrArg Sigma.fst (c.blockLabelIndex.injective h)⟩

def blockPath (i : Fin c.blockSize) : Finset (Fin c.blockCoinCount) :=
  Finset.univ.map (c.blockPathEmbedding i)

def blockLeafPass (pilot : ℝ) (y : Reports c.blockSize) (i : Fin c.blockSize) (j : ℕ) : Bool :=
  c.blockNodePass pilot y j (c.blockAncestor j i)

theorem blockProb_path (pilot : ℝ) (y : Reports c.blockSize) (i : Fin c.blockSize) (j : Fin c.depth) :
    c.blockProb pilot y (c.blockPathEmbedding i j) =
      Search.branchProbability (c.branchCount j) (c.blockLeafPass pilot y i j) := by
  have h : c.blockLabelIndex.symm (c.blockPathEmbedding i j) = ⟨j,c.blockAncestor j i⟩ :=
    c.blockLabelIndex.symm_apply_apply _
  change c.blockProbAt pilot y (c.blockLabelIndex.symm (c.blockPathEmbedding i j)) =
    c.blockProbAt pilot y ⟨j,c.blockAncestor j i⟩
  rw [h]

end TreeSearchParameters
end
end V8.RealModel

