import V8Math.PolicyAccess

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem HalfCap.reindex {B : J → I → ℝ} (h : HalfCap B) (u : K → J) :
    HalfCap (fun k => B (u k)) := by
  classical
  intro w i
  let a := fun j : J => ∑ k, if j = u k then w k else 0
  have he : rowMix (fun k => B (u k)) w = rowMix B a := by
    funext l
    simp only [a,rowMix,Finset.sum_mul,ite_mul,zero_mul]
    rw [Finset.sum_comm]
    simp
  rw [he]
  exact h _ _

theorem HalfCap.first {m n : ℕ} {B : Fin m → I → ℝ} (h : HalfCap B) (hn : n ≤ m) :
    HalfCap (fun j : Fin n => B (Fin.castLE hn j)) :=
  h.reindex (Fin.castLE hn)

theorem leverage_unit_bound {B : J → I → ℝ} {C : K → I → ℝ}
    (he : SameRowSpace B C) (ho : OrthoRows C) {v : I → ℝ}
    (hv : v ∈ Set.range (rowMix B)) (hu : ∑ i, v i^2 = 1) (i : I) :
    |v i|^2 ≤ leverage C i := by
  rw [show Set.range (rowMix B) = Set.range (rowMix C) from he] at hv
  obtain ⟨w,rfl⟩ := hv
  rw [ortho_mix_energy ho] at hu
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (fun j => C j i)
  rw [hu,one_mul] at h
  rw [sq_abs]
  exact h

theorem pair_triple_recovery (x : Fin 3 → ℝ) :
    rowRead ![1,1,1] x-rowRead ![1,1,0] x = x 2 := by
  simp [rowRead,Fin.sum_univ_succ]

end
end V8.RealModel
