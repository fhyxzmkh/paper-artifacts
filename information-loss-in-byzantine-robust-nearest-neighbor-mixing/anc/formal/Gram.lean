import Graph
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
open Finset Submodule
open scoped RealInnerProductSpace
noncomputable section
namespace NNM
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def SameGram (X Y : ι → E) : Prop :=
  ∀ i j, ⟪X i, X j⟫ = ⟪Y i, Y j⟫

lemma combine_inner (a b : ι → ℝ) (X : ι → E) :
    ⟪combine a X, combine b X⟫ = ∑ j, ∑ i, b j * (a i * ⟪X i, X j⟫) := by
  simp only [combine,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]

lemma same_inner (X Y : ι → E) (h : SameGram X Y) (a b : ι → ℝ) :
    ⟪combine a X,combine b X⟫ = ⟪combine a Y,combine b Y⟫ := by
  unfold SameGram at h
  simp only [combine_inner,h]

-- Gram-only release. Knowing every inner product against the released
-- reports is equivalent to knowing the projection onto their span.
theorem gram_fiber (X : ι → E) (W : ι → ι → ℝ) (w : ι → ℝ) (T : E) :
    (∃ Y : ι → E, SameGram X Y ∧ (∀ i, combine (W i) Y = combine (W i) X) ∧
       combine w Y = T) ↔
    ‖combine w X‖ = ‖T‖ ∧ ∀ i, ⟪combine w X - T, combine (W i) X⟫ = 0 := by
  constructor
  · rintro ⟨Y,h,e,rfl⟩
    constructor
    · have b := same_inner X Y h w w
      rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at b
      nlinarith [norm_nonneg (combine w X),norm_nonneg (combine w Y)]
    · intro i
      rw [inner_sub_left,same_inner X Y h w (W i),e,sub_self]
  · rintro ⟨n,h⟩
    let K := (ℝ ∙ (combine w X - T))ᗮ
    let R := K.reflection
    have move : R (combine w X) = T := Submodule.reflection_sub n
    have fix (i : ι) : R (combine (W i) X) = combine (W i) X :=
      (K.reflection_eq_self_iff _).mpr (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (h i))
    refine ⟨fun i => R (X i),fun i j => (R.inner_map_map (X i) (X j)).symm,?_,?_⟩
    · intro i
      exact (equivariant R.toLinearEquiv.toLinearMap X (W i)).trans (fix i)
    · exact (equivariant R.toLinearEquiv.toLinearMap X w).trans move

-- Row-space failure produces a direction orthogonal to every row
-- with strictly positive inner product against the target.
omit [Fintype ι] in
theorem row_witness [FiniteDimensional ℝ E] (W : ι → E) (w : E)
    (outside : w ∉ span ℝ (Set.range W)) :
    ∃ z : E, (∀ i, ⟪W i,z⟫ = 0) ∧ 0 < ⟪w,z⟫ := by
  let S := span ℝ (Set.range W)
  let z := w-S.starProjection w
  have hz : z ∈ Sᗮ := S.sub_starProjection_mem_orthogonal w
  have ne : z ≠ 0 := fun e => outside (by
    rw [show w = S.starProjection w from sub_eq_zero.mp e]
    exact S.starProjection_apply_mem w)
  refine ⟨z,fun i => hz _ (subset_span (Set.mem_range_self i)),?_⟩
  have a : ⟪z,z⟫ = ⟪w,z⟫ := by
    change ⟪w - S.starProjection w,z⟫ = _
    rw [inner_sub_left,hz _ (S.starProjection_apply_mem w),sub_zero]
  rw [←a,real_inner_self_eq_norm_sq]
  exact pow_pos (norm_pos_iff.mpr ne) 2

end NNM
