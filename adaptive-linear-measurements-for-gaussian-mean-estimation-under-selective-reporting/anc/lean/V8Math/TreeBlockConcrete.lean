import V8Math.TreeBlockInverse
import V8Math.SearchPilot

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 440000

namespace V8.RealModel
noncomputable section
namespace TreeSearchParameters

attribute [local instance] Classical.propDecidable

variable (c : TreeSearchParameters)

def blockLevelHazard (j : ℕ) : ℝ :=
  2*exp (-(1/256)*treeNodeScale c.t (treePowerAt c.t gamma c.blockPower j))

def blockLevelPenalty (j : ℕ) : ℝ :=
  2*(treeLevelNodes c.t gamma c.blockPower (j+1):ℝ)^6

theorem blockFailed_hit_mass {μ ε pilot : ℝ} {P : Measure ℝ}
    (hp : InBand μ ε P) (hμ : μ ∈ Icc (-1:ℝ) 1) (he : ε ∈ Ioc (0:ℝ) (1/2))
    (ht : 128 ≤ c.t) (hD : 16384 ≤ c.divisor)
    (hPilot : |pilot-(∫ x, x ∂P)| ≤ 1/(16*c.t)) {A : Set ℝ} (mA : MeasurableSet A)
    (hA : ∀ x ∈ A, Search.treeBaseTail c.t ≤ |x|) (i : Fin c.blockSize) (j : Fin c.depth) :
    (copies P c.blockSize).real (((fun y : Reports c.blockSize => y i) ⁻¹' A) ∩
      c.blockFailed pilot j (c.blockAncestor j i)) ≤ P.real A*c.blockLevelHazard j := by
  let _ := hp.1
  let s := c.blockMembers j (c.blockAncestor j i)
  have ht1 : 1 ≤ c.t := by linarith
  have ht0 : 0 < c.t := by linarith
  have hsi : i ∈ s := c.mem_blockAncestor i j
  have hcard : 2 ≤ s.card := by
    rw [show s.card = 2^treePowerAt c.t gamma c.blockPower j from c.blockMembers_card _ _]
    exact show (2:ℕ)^1 ≤ 2^treePowerAt c.t gamma c.blockPower j from
      pow_le_pow_right₀ (by decide) (Nat.pos_of_ne_zero (c.depth_min j j.isLt))
  have hst : (s.card:ℝ) ≤ c.t^2 := by
    rw [show s.card = 2^treePowerAt c.t gamma c.blockPower j from c.blockMembers_card _ _]
    apply le_trans ((by exact_mod_cast
      (pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) (treePowerAt_le c.t gamma c.blockPower j))))
      (c.blockSize_le ht1 (by linarith))
  have hb := Search.node_miss_hit_mass hp ⟨he.1.le,he.2⟩ ht0 hsi hcard hst hPilot mA
    (fun x hx => Search.tail_hit_centered_deviation hp he hμ ht (hA x hx))
  have hhit := Search.list_hit_mass (P:=P) i mA
  simp only [listLaw] at hb hhit
  rw [hhit] at hb
  have hEq : -c.t^2/(256*s.card) =
      -(1/256)*treeNodeScale c.t (treePowerAt c.t gamma c.blockPower j) := by
    rw [show s.card = 2^treePowerAt c.t gamma c.blockPower j from c.blockMembers_card _ _,
      Nat.cast_pow,Nat.cast_ofNat,treeNodeScale]
    ring
  rw [hEq] at hb
  exact hb

theorem blockLeaf_moment_bound {m : ℕ} (hm : m = 2 ∨ m = 4) (pilot : ℝ)
    (ht : 1 ≤ c.t) (hD : 16384 ≤ c.divisor) (y : Reports c.blockSize) (i : Fin c.blockSize) :
    (∫ u, (Search.visitWeight (c.blockPath i) (c.blockProb pilot y) u-1)^m ∂uniformSample c.blockCoinCount) ≤
      ∑ j : Fin c.depth, if y ∈ c.blockFailed pilot j (c.blockAncestor j i) then c.blockLevelPenalty j else 0 := by
  have hh := Search.leaf_moments_by_failures (c.blockPathEmbedding i) c.branchCount
    (c.blockLeafPass pilot y i) (c.blockProb_path pilot y i)
    (fun _ hj => c.branchCount_internal_le ht hD hj) (c.blockProb_mem pilot y)
  have hF : (2*∑ j ∈ Finset.range c.depth,
      if c.blockLeafPass pilot y i j then 0 else (∏ x ∈ Finset.range (j+1), (c.branchCount x:ℝ))^6) =
      ∑ j : Fin c.depth, if y ∈ c.blockFailed pilot j (c.blockAncestor j i) then c.blockLevelPenalty j else 0 := by
    rw [Finset.mul_sum]
    simp_rw [c.branchCount_product]
    rw [Finset.sum_range]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : y ∈ c.blockFailed pilot j (c.blockAncestor j i) <;>
      simp [blockLeafPass,blockNodePass,blockLevelPenalty,h]
  rw [hF] at hh
  rcases hm with rfl|rfl
  · exact hh.1
  · exact hh.2

end TreeSearchParameters
end
end V8.RealModel

