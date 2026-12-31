import V8Math.CapGeometry
import Mathlib.Analysis.InnerProductSpace.PiL2

open Module
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace V8.RealModel
noncomputable section

variable {ι κ ρ : Type} [Fintype ι] [Fintype κ] [Fintype ρ]

/-- The linear map whose range is exactly the span of the input rows. -/
def rowOperator (a : κ → ι → ℝ) : (κ → ℝ) →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun w := WithLp.toLp 2 (rowMix a w)
  map_add' u v := by
    ext i
    change rowMix a (u+v) i = rowMix a u i + rowMix a v i
    simp [rowMix,add_mul,Finset.sum_add_distrib]
  map_smul' r w := by
    ext i
    change rowMix a (r • w) i = r * rowMix a w i
    simp [rowMix,Finset.mul_sum,mul_assoc]

theorem rows_basis {W : Submodule ℝ (EuclideanSpace ℝ ι)}
    (b : OrthonormalBasis ρ ℝ W) :
    OrthoRows (fun j i => (b j).val i) := by
  classical
  intro j k
  have h := orthonormal_iff_ite.mp b.orthonormal j k
  rw [Submodule.coe_inner,PiLp.inner_apply] at h
  simpa only [RCLike.inner_apply,conj_trivial,mul_comm] using h

theorem rows_basis_mix {W : Submodule ℝ (EuclideanSpace ℝ ι)}
    (b : OrthonormalBasis ρ ℝ W) (w : ρ → ℝ) (i : ι) :
    (b.repr.symm (WithLp.toLp 2 w)).val i = rowMix (fun j l => (b j).val l) w i := by
  let e : W →ₗ[ℝ] ℝ := (EuclideanSpace.proj i).toLinearMap.comp W.subtype
  change e (b.repr.symm (WithLp.toLp 2 w)) = _
  rw [← b.sum_repr_symm,map_sum]
  simp only [map_smul]
  rfl

theorem rowOperator_basis (a : κ → ι → ℝ)
    (b : OrthonormalBasis ρ ℝ (rowOperator a).range) :
    SameRowSpace a (fun j i => (b j).val i) := by
  ext y
  constructor
  · rintro ⟨w,rfl⟩
    let x : (rowOperator a).range := ⟨rowOperator a w,w,rfl⟩
    refine ⟨(b.repr x).ofLp,?_⟩
    ext i
    rw [← rows_basis_mix]
    change (b.repr.symm (b.repr x)).val i = _
    rw [b.repr.symm_apply_apply]
    rfl
  · rintro ⟨w,rfl⟩
    obtain ⟨v,hv⟩ := (b.repr.symm (WithLp.toLp 2 w)).property
    refine ⟨v,?_⟩
    ext i
    rw [← rows_basis_mix,← hv]
    rfl

/-- No dependence on a measurable choice of bases across design seeds. -/
theorem exists_ortho_rows (a : κ → ι → ℝ) :
    ∃ k ≤ Fintype.card κ, ∃ b : Fin k → ι → ℝ, OrthoRows b ∧ SameRowSpace a b := by
  let W := (rowOperator a).range
  have hr := LinearMap.finrank_range_le (rowOperator a)
  rw [Module.finrank_pi] at hr
  let b := stdOrthonormalBasis ℝ W
  exact ⟨_,hr,_,rows_basis b,rowOperator_basis a b⟩

omit [Fintype ι] in
theorem row_mem_mix (a : κ → ι → ℝ) (j : κ) : a j ∈ Set.range (rowMix a) := by
  classical
  refine ⟨fun k => if j = k then 1 else 0,?_⟩
  ext i
  simp [rowMix]

theorem rowRead_mix (a : ρ → ι → ℝ) (w : ρ → ℝ) (y : ι → ℝ) :
    rowRead (rowMix a w) y = rowRead w (fun j => rowRead (a j) y) := by
  simp only [rowRead,rowMix,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

end
end V8.RealModel
