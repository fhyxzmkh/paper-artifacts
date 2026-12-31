import V8Math.PlanTransport

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

theorem rename_half (e : I ≃ J) (u : K ≃ L) {a : L → J → ℝ} (ha : HalfCap a) :
    HalfCap (renameRows e u a) := by
  intro w i
  have hm (x : I) : rowMix (renameRows e u a) w x = rowMix a (relabel u w) (e x) := by
    unfold rowMix
    rw [← u.sum_comp (fun l => relabel u w l * a l (e x))]
    simp only [relabel,Equiv.symm_apply_apply,renameRows]
  simp_rw [hm]
  rw [e.sum_comp (fun j => rowMix a (relabel u w) j ^ 2)]
  exact ha _ _

theorem half_minimax (e : I ≃ J) (u : K ≃ L) (b : Bool) (ε : ℝ) :
    linearMinimax (HalfCap (ι := I) (κ := K)) b ε =
      linearMinimax (HalfCap (ι := J) (κ := L)) b ε := by
  apply rename_minimax e u
  intro a
  refine ⟨rename_half e u,fun h => ?_⟩
  have he : renameRows e.symm u.symm (renameRows e u a) = a := by
    funext i j
    simp only [renameRows,Equiv.apply_symm_apply]
  exact he ▸ rename_half e.symm u.symm h

omit [Fintype I] [Fintype J] [Fintype K] [Fintype L] in
theorem rename_pairs (e : I ≃ J) (u : K ≃ L) {f : I → I} {g : J → J}
    (hc : ∀ i, e (f i) = g (e i)) (a : L → J → ℝ) :
    WithinPairs g a ↔ WithinPairs f (renameRows e u a) := by
  constructor
  · intro h k i
    rw [renameRows,renameRows,hc]
    exact h _ _
  · intro h l j
    have ht := h (u.symm l) (e.symm j)
    simpa only [renameRows,hc,Equiv.apply_symm_apply] using ht

omit [Fintype K] [Fintype L] in
theorem pair_minimax (e : I ≃ J) (u : K ≃ L) {f : I → I} {g : J → J}
    (hc : ∀ i, e (f i) = g (e i)) (b : Bool) (ε : ℝ) :
    linearMinimax (WithinPairs (κ := K) f) b ε = linearMinimax (WithinPairs (κ := L) g) b ε :=
  rename_minimax e u (rename_pairs e u hc) b ε

end
end V8.RealModel
