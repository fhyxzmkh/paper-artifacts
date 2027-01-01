import Game
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
open Finset Module
noncomputable section
namespace NNM
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem compact_hull (X : Set E) (hx : IsCompact X) : IsCompact (convexHull ℝ X) := by
  let : CompactSpace X := isCompact_iff_compactSpace.mp hx
  let C (k : ℕ) := (stdSimplex ℝ (Fin k)) × (Fin k → X)
  let f (k : ℕ) (v : C k) : E := ∑ i, v.1.val i • (v.2 i).val
  have c (k : ℕ) : IsCompact (Set.range (f k)) := by
    -- A compact parameter space for laws with this many atoms.
    have : CompactSpace (C k) := by unfold C; infer_instance
    apply isCompact_range
    unfold f
    apply continuous_finsetSum
    intro i _
    exact ((continuous_apply i).comp (continuous_subtypeVal.comp continuous_fst)).smul
      (continuous_subtypeVal.comp ((continuous_apply i).comp continuous_snd))
  have eq : convexHull ℝ X = ⋃ k ∈ Set.Iic (finrank ℝ E + 1), Set.range (f k) := by
    ext y
    simp only [Set.mem_iUnion,Set.mem_Iic]
    constructor
    · intro hy
      obtain ⟨ι,fi,z,w,hz,ind,p,s,e⟩ := eq_pos_convex_span_of_mem_convexHull hy
      let a := (Fintype.equivFin ι).symm
      have le : Fintype.card ι ≤ finrank ℝ E + 1 :=
        ind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      refine ⟨_,le,(⟨fun i => w (a i),fun i => (p _).le,(Equiv.sum_comp a w).trans s⟩,
        fun i => ⟨z (a i),hz (Set.mem_range_self _)⟩),?_⟩
      exact (Equiv.sum_comp a (fun i => w i • z i)).trans e
    rintro ⟨k,_,v,rfl⟩
    exact mem_convexHull_iff_exists_fintype.mpr
      ⟨Fin k,inferInstance,v.1.val,fun i => (v.2 i).val,v.1.property.1,v.1.property.2,
        fun i => (v.2 i).property,rfl⟩
  rw [eq]
  exact (Set.finite_Iic _).isCompact_biUnion fun k _ => c k
end NNM
