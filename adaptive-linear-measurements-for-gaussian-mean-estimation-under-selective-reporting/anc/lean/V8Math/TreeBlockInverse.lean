import V8Math.TreeBlockGeometry

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 450000

namespace V8.RealModel
noncomputable section
namespace TreeSearchParameters

variable (c : TreeSearchParameters)

theorem blockPath_inverse_bound (ht : 1 ≤ c.t) (hD : 16384 ≤ c.divisor)
    (pilot : ℝ) (y : Reports c.blockSize) (i : Fin c.blockSize) :
    (Search.visitProbability (c.blockPath i) (c.blockProb pilot y))⁻¹ ≤ (c.blockSize:ℝ)^2 := by
  unfold blockPath
  rw [Search.visit_inverse_branch_product (k:=c.depth) (d:=c.blockCoinCount)
    (q:=c.blockProb pilot y) (c.blockPathEmbedding i) c.branchCount
    (c.blockLeafPass pilot y i) (c.blockProb_path pilot y i)]
  have hB : (∏ k ∈ Finset.range c.depth, (c.branchCount k:ℝ)) = (c.blockSize:ℝ) := by
    rw [c.branchCount_product]
    exact congrArg (Nat.cast : ℕ → ℝ) (by
      unfold treeLevelNodes
      rw [c.depth_finishes ht hD,Nat.sub_zero])
  calc
    _ ≤ (∏ k ∈ Finset.range c.depth, (c.branchCount k:ℝ))^2 :=
      Search.inverse_product_bound c.depth c.branchCount (c.blockLeafPass pilot y i)
        (fun _ hj => c.branchCount_internal_le ht hD hj)
    _ = _ := congrArg (fun b : ℝ => b^2) hB

end TreeSearchParameters
end
end V8.RealModel

