import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.LocallyConvex.WeakSpace

set_option autoImplicit false

namespace Paper

open Set NormedSpace Topology
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem realHilbert_inclusionInDoubleDual_surjective :
    Function.Surjective (inclusionInDoubleDual ℝ H) := by
  let d : H ≃ₗᵢ[ℝ] StrongDual ℝ H := InnerProductSpace.toDual ℝ H
  intro g
  let f : StrongDual ℝ H := g.comp d.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨d.symm f, ?_⟩
  ext v
  obtain ⟨x,rfl⟩ := d.surjective v
  change ⟪x, d.symm f⟫ = g (d x)
  rw [real_inner_comm]
  exact InnerProductSpace.toDual_symm_apply

/-- Closed bounded convex subsets of a real Hilbert space are weakly compact. -/
theorem realHilbert_isCompact_toWeakSpace_image {S : Set H}
    (hclosed : IsClosed S) (hconv : Convex ℝ S) (hb : Bornology.IsBounded S) :
    IsCompact ((toWeakSpace ℝ H) '' S) := by
  rw [← hclosed.closure_eq, hconv.toWeakSpace_closure ℝ]
  apply NormedSpace.isCompact_closure_of_isBounded ℝ H
  · rwa [Set.preimage_image_eq _ (toWeakSpace ℝ H).injective]
  · have hsurj : Function.Surjective (inclusionInDoubleDualWeak ℝ H) := by
      intro v
      obtain ⟨x,hx⟩ := realHilbert_inclusionInDoubleDual_surjective v
      exact ⟨toWeakSpace ℝ H x, congrArg StrongDual.toWeakDual hx⟩
    rw [hsurj.range_eq]
    exact subset_univ _

end Paper

