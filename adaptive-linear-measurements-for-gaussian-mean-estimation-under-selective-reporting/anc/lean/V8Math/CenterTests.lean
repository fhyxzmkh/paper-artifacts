import V8Math.CenterDual

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open InformationTheory

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {P Q : Measure X} {R : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  [IsProbabilityMeasure R] {Z : X → Y} {H : X → ℝ} {g : Y → ℝ} {η : ℝ}

theorem sign_dual_test (hη : 0 ≤ η) (mz : Measurable Z)
    (hp : klDiv (P.map Z) R ≤ ENNReal.ofReal η) (hq : klDiv (Q.map Z) R ≤ ENNReal.ofReal η)
    (mg : Measurable g) (hl : MemLp (fun x => g (Z x)) 2 P) (hr : MemLp (fun x => g (Z x)) 2 Q) :
    ((∫ x, dualPay 1 (g (Z x)) ∂P)+(∫ x, dualPay (-1) (g (Z x)) ∂Q))/2 ≤ η := by
  have hm (a : ℝ) : Measurable (fun z => dualPay a (g z)) := by unfold dualPay;fun_prop
  have h1 := kl_observed_test hη hp mz (hm 1) (dualPay_int (memLp_const _) hl)
    (dualPay_exp mg _)
  have h2 := kl_observed_test hη hq mz (hm (-1)) (dualPay_int (memLp_const _) hr)
    (dualPay_exp mg _)
  have he : (∫ y, Real.exp (dualPay 1 (g y))+Real.exp (dualPay (-1) (g y)) ∂R) ≤ 2 := by
    refine (integral_mono ((dualPay_exp mg 1).add (dualPay_exp mg (-1))) (integrable_const 2)
      (fun y => dualPay_pair (g y))).trans_eq ?_
    simp
  rw [integral_add (dualPay_exp mg _) (dualPay_exp mg _)] at he
  linarith only [h1,h2,he]

theorem gauss_dual_test (hη : 0 ≤ η) (mz : Measurable Z) (mh : Measurable H)
    (hk : klDiv (P.map (fun x => (Z x,H x))) (R.prod standardG) ≤ ENNReal.ofReal η)
    (mg : Measurable g) (hl : MemLp (fun x => g (Z x)) 2 P) (hh : MemLp H 2 P) :
    (∫ x, dualPay (H x) (g (Z x)) ∂P) ≤ η := by
  have hm : Measurable (fun z : Y × ℝ => dualPay z.2 (g z.1)) := by unfold dualPay;fun_prop
  have hi := kl_observed_test hη hk (mz.prodMk mh) hm (dualPay_int hh hl) (dualPay_gauss mg R).1
  rw [(dualPay_gauss mg R).2,add_sub_cancel_right] at hi
  exact hi

end
end V8.RealModel
