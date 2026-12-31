import V8Math.JointTest
import V8Math.FairLaw

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open InformationTheory

variable {X Y J : Type} [MeasurableSpace X] [MeasurableSpace Y] [Fintype J]
    {T : X → Y} {U : X → J → ℝ} {P Q : Measure X} {R : Measure Y} {η : ℝ}
    {g : Y → ℝ} {a : J → Y → ℝ}

def jointReward (T : X → Y) (U : X → J → ℝ) (g : Y → ℝ) (a : J → Y → ℝ) (p : Bool × X) :=
  jointPay (fairSign p) g a (T p.2,U p.2)

theorem jointReward_meas (mt : Measurable T) (mu : Measurable U) (mg : Measurable g)
    (ma : ∀ i, Measurable (a i)) : Measurable (jointReward T U g a) := by
  have hs : Measurable (fairSign (X := X)) := fairSign_meas
  unfold jointReward jointPay vectorPay dualPay
  fun_prop

theorem joint_dual_test [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (hη : 0 ≤ η) (mt : Measurable T) (mu : Measurable U)
    (hp : klDiv (P.map (fun x => (T x,U x))) (R.prod (gaussianRows J)) ≤ ENNReal.ofReal η)
    (hq : klDiv (Q.map (fun x => (T x,U x))) (R.prod (gaussianRows J)) ≤ ENNReal.ofReal η)
    (mg : Measurable g) (ma : ∀ i, Measurable (a i))
    (hi : Integrable (jointReward T U g a) (fairLaw P Q)) :
    (∫ p, jointReward T U g a p ∂fairLaw P Q) ≤ η := by
  have hm := jointReward_meas mt mu mg ma
  obtain ⟨hl,hr⟩ := (fairLaw_int hm).mp hi
  have h1 := kl_observed_test hη hp (mt.prodMk mu) (jointPay_meas mg ma 1) hl
    (jointPay_gauss mg ma 1 R).1
  have h2 := kl_observed_test hη hq (mt.prodMk mu) (jointPay_meas mg ma (-1)) hr
    (jointPay_gauss mg ma (-1) R).1
  rw [(jointPay_gauss mg ma 1 R).2] at h1
  rw [(jointPay_gauss mg ma (-1) R).2] at h2
  have he : (∫ y, Real.exp (dualPay 1 (g y))+Real.exp (dualPay (-1) (g y)) ∂R) ≤ 2 := by
    refine (integral_mono ((dualPay_exp mg 1).add (dualPay_exp mg (-1))) (integrable_const 2)
      (fun y => dualPay_pair (g y))).trans_eq ?_
    simp
  rw [integral_add (dualPay_exp mg _) (dualPay_exp mg _)] at he
  rw [fairLaw_mean hm hi]
  change ((∫ x, jointPay 1 g a (T x,U x) ∂P)+(∫ x, jointPay (-1) g a (T x,U x) ∂Q))/2 ≤ η
  linarith only [h1,h2,he]

end
end V8.RealModel
