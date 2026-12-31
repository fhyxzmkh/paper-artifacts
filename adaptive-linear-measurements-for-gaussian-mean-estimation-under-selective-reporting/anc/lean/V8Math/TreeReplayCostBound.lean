import V8Math.TreeReplayCost

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 240000

namespace V8.RealModel
noncomputable section
namespace TreeSearchParameters

variable (c : TreeSearchParameters)

theorem nonfinal_block_scale (ht : 1 ≤ c.t) (hD : 16384 ≤ c.divisor)
    {j : ℕ} (hj : j < c.depth) : c.divisor ≤ treeNodeScale c.t (treePowerAt c.t gamma c.blockPower j) := by
  have hpower : 0 < treePowerAt c.t gamma c.blockPower j := Nat.pos_of_ne_zero (c.depth_min j hj)
  have ha : 0 < c.blockPower := hpower.trans_le (treePowerAt_le c.t gamma c.blockPower j)
  have hb : (1:ℝ) < (2:ℝ)^c.blockPower := by
    simpa only [pow_zero] using pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) ha
  have hmax := (treeInitialPower_bounds c.feedback c.t c.divisor).1
  have hbD : (2:ℝ)^c.blockPower ≤ roundWeight c.feedback c.t/c.divisor :=
    (le_max_iff.mp hmax).resolve_left (not_le_of_gt hb)
  have hd0 : 0 < c.divisor := by linarith
  have hw : roundWeight c.feedback c.t ≤ c.t^2 := div_le_self (sq_nonneg _) (depthAt_one _ ht)
  have hs0 : c.divisor ≤ treeNodeScale c.t c.blockPower := by
    unfold treeNodeScale
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact ((le_div_iff₀ hd0).mp hbD).trans hw
  exact hs0.trans (treeNodeScale_antitone c.t (treePowerAt_le c.t gamma c.blockPower j))

theorem level_nodes_double (ht : 1 ≤ c.t) (hD : 16384 ≤ c.divisor)
    {j : ℕ} (hj : j < c.depth) :
    2*treeLevelNodes c.t gamma c.blockPower j ≤ treeLevelNodes c.t gamma c.blockPower (j+1) := by
  have hs := c.nonfinal_block_scale ht hD hj
  have hγ : 1 ≤ gamma*treeNodeScale c.t (treePowerAt c.t gamma c.blockPower j) := by
    unfold gamma
    linarith
  have hsplit := treeSplitPower_pos (Nat.pos_of_ne_zero (c.depth_min j hj)) hγ
  have hp : 2 ≤ (2:ℕ)^treeSplitPower c.t gamma (treePowerAt c.t gamma c.blockPower j) := by
    simpa only [pow_one] using pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) hsplit
  rw [treeLevelNodes_next,mul_comm 2]
  exact Nat.mul_le_mul_left _ hp

theorem blockCost_le (ht : 1 ≤ c.t) (hD : 16384 ≤ c.divisor)
    (w : c.actualInput) (b : Fin c.blocks) : c.blockCost w b ≤ 2*c.blockSize := by
  let D := treeLevelNodes c.t gamma c.blockPower
  have hlevel (j : Fin (c.feedback+1)) :
      c.blockLevelCost w b j ≤ if j.val ≤ c.depth then D j.val else 0 := by
    by_cases hj : j.val ≤ c.depth
    · unfold blockLevelCost
      rw [ite_eq_left hj,ite_eq_left hj]
      calc
        _ ≤ ∑ _i : Fin (D j.val), (1:ℕ) := Finset.sum_le_sum (fun i _ => by split <;> decide)
        _ = D j.val := by simp
    · rw [blockLevelCost,ite_eq_right hj,ite_eq_right hj]
  have hsum (j : ℕ) (hj : j ≤ c.depth) : (∑ d ∈ Finset.range j, D d) ≤ D j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ]
      have hlt : j < c.depth := Nat.lt_of_succ_le hj
      have hh : 2*D j ≤ D (j+1) := c.level_nodes_double ht hD hlt
      have hp := ih hlt.le
      omega
  have hlast : D c.depth = c.blockSize := by
    unfold D treeLevelNodes
    rw [c.depth_finishes ht hD,Nat.sub_zero]
  unfold blockCost
  apply (Finset.sum_le_sum fun j _ => hlevel j).trans
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if j ≤ c.depth then D j else 0)]
  have he : (Finset.range (c.feedback+1)).filter (fun j => j ≤ c.depth) = Finset.range (c.depth+1) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    have := c.depth_le
    omega
  rw [← Finset.sum_filter,he,Finset.sum_range_succ,← hlast]
  have hh := hsum c.depth le_rfl
  omega

end TreeSearchParameters
end
end V8.RealModel

