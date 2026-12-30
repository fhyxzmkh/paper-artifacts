import Paper.MomentSupport
import Paper.L2MomentConvex
import Paper.CompactSupport

set_option autoImplicit false

namespace Paper

open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace

variable {α ι : Type*} [MeasurableSpace α] [Fintype ι]
variable {μ : Measure α} [IsProbabilityMeasure μ]

noncomputable def l2LinearObservable (f : ι → Lp ℝ 2 μ) (l : StrongDual ℝ (ι → ℝ)) :
    Lp ℝ 2 μ := by
  classical
  exact ∑ j, l (Pi.single j 1) • f j

theorem dual_apply_eq_sum_single [DecidableEq ι] (l : StrongDual ℝ (ι → ℝ)) (x : ι → ℝ) :
    l x = ∑ j, x j*l (Pi.single j 1) := by
  classical
  have hx : (∑ j : ι, x j • Pi.single j (1 : ℝ)) = x := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne (Ne.symm hj)]
    · simp
  conv_lhs => rw [← hx]
  simp only [map_sum,map_smul,smul_eq_mul]

theorem dual_l2MomentVector (f : ι → Lp ℝ 2 μ) (l : StrongDual ℝ (ι → ℝ)) (w : Lp ℝ 2 μ) :
    l (l2MomentVector μ f w) = ⟪l2LinearObservable f l,w⟫ / ⟪constL2 μ 1,w⟫ := by
  classical
  rw [dual_apply_eq_sum_single]
  unfold l2MomentVector l2LinearObservable
  rw [sum_inner, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_smul_left, div_mul_eq_mul_div, mul_comm (l (Pi.single j 1))]

omit [Fintype ι] in
theorem l2MomentBody_nonempty (μ : Measure α) [IsProbabilityMeasure μ]
    {R : ℝ} (hR : 1 ≤ R) (f : ι → Lp ℝ 2 μ) : (l2MomentBody μ R f).Nonempty :=
  ⟨l2MomentVector μ f (constL2 μ 1), constL2 μ 1, constL2_one_mem_l2WeightBox hR, rfl⟩

theorem supportProfile_compactSupport_l2MomentBody (f : ι → Lp ℝ 2 μ) {R : ℝ} (hR : 1 ≤ R)
    (l : StrongDual ℝ (ι → ℝ)) :
    supportProfile μ R (l2LinearObservable f l) (compactSupport (l2MomentBody μ R f) l) = 0 := by
  apply (supportProfile_eq_zero_iff_isGreatest (l2LinearObservable f l) hR _).2
  have he : l '' l2MomentBody μ R f =
    (fun w : Lp ℝ 2 μ => ⟪l2LinearObservable f l,w⟫ / ⟪constL2 μ 1,w⟫) '' l2WeightBox μ R := by
    unfold l2MomentBody
    rw [Set.image_image]
    congr 1
    funext w
    exact dual_l2MomentVector f l w
  rw [← he]
  exact compactSupport_isGreatest (compact_l2MomentBody μ R f) (l2MomentBody_nonempty μ hR f) l

end Paper

