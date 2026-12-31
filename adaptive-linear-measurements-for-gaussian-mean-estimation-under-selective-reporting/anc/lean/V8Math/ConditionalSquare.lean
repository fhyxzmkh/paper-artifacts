import V8Math.CopiesJoint

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem conditional_square_upper {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure X} {Q : Measure Y} [SFinite P] [SFinite Q] {L : X × Y → ℝ} {g : X → ℝ}
    (ml : Measurable L) (hl : ∀ x, MemLp (fun y => L (x,y)) 2 Q)
    (hi : Integrable g P) (hu : ∀ x, (∫ y, L (x,y)^2 ∂Q) ≤ g x) :
    Integrable (fun p => L p^2) (P.prod Q) ∧
    (∫ p, L p^2 ∂P.prod Q) ≤ ∫ x, g x ∂P := by
  have hm : Measurable (fun p => L p^2) := ml.pow_const _
  have hj : Integrable (fun p => L p^2) (P.prod Q) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ (fun x => (hl x).integrable_sq),?_⟩
    apply hi.mono' (hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
    filter_upwards with x
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hu x
  refine ⟨hj,?_⟩
  rw [integral_prod _ hj]
  exact integral_mono hj.integral_prod_left hi hu

end
end V8.RealModel
