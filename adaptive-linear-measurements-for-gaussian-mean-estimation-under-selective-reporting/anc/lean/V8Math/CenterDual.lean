import V8Math.CenterKL
import V8Math.CapFiber

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open InformationTheory

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {P : Measure X} {Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {T : X → Y} {η : ℝ}

theorem kl_observed_test (hη : 0 ≤ η) (hk : klDiv (P.map T) Q ≤ ENNReal.ofReal η)
    (mt : Measurable T) {f : Y → ℝ} (mf : Measurable f)
    (hi : Integrable (fun x => f (T x)) P)
    (he : Integrable (fun y => Real.exp (f y)) Q) :
    (∫ x, f (T x) ∂P) ≤ η+(∫ y, Real.exp (f y) ∂Q)-1 := by
  let _ : IsProbabilityMeasure (P.map T) :=
    (Measure.isProbabilityMeasure_map_iff mt.aemeasurable).mpr inferInstance
  have hp := (integrable_map_measure mf.aestronglyMeasurable mt.aemeasurable).mpr hi
  obtain ⟨ha,hl⟩ := klDiv_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hk)
  let _ := isProbabilityMeasure_tilted he
  have hj := integral_llr_add_sub_measure_univ_nonneg
    (ha.trans (absolutelyContinuous_tilted he)) (integrable_llr_tilted_right ha hp hl he)
  rw [probReal_univ,probReal_univ,integral_llr_tilted_right ha hp he hl] at hj
  have hc := ENNReal.toReal_mono ENNReal.ofReal_ne_top hk
  rw [ENNReal.toReal_ofReal hη,toReal_klDiv_of_measure_eq ha (by simp)] at hc
  have ht : 0 < ∫ y, Real.exp (f y) ∂Q := by
    rw [integral_pos_iff_support_of_nonneg (fun y => (Real.exp_pos (f y)).le) he]
    simp [Function.support,Real.exp_ne_zero]
  rw [← integral_map mt.aemeasurable mf.aestronglyMeasurable]
  linarith [Real.log_le_sub_one_of_pos ht]

def dualPay (w x : ℝ) := x*w-x^2/2

omit [IsProbabilityMeasure P] in
theorem dualPay_int {g f : X → ℝ} (hg : MemLp g 2 P) (hf : MemLp f 2 P) :
    Integrable (fun x => dualPay (g x) (f x)) P :=
  (hf.integrable_mul hg).sub (hf.integrable_sq.div_const _)

theorem dualPay_pair (x : ℝ) :
    Real.exp (dualPay 1 x)+Real.exp (dualPay (-1) x) ≤ 2 := by
  rw [show dualPay 1 x = signPay 1 x by unfold dualPay signPay;ring,
    show dualPay (-1) x = signPay (-1) x by unfold dualPay signPay;ring]
  exact signPay_exp one_ne_zero _

theorem dualPay_exp {g : Y → ℝ} (mg : Measurable g) (w : ℝ) :
    Integrable (fun y => Real.exp (dualPay w (g y))) Q := by
  have hm : Measurable (fun y => Real.exp (dualPay w (g y))) := by unfold dualPay;fun_prop
  refine Integrable.of_bound hm.aestronglyMeasurable (Real.exp (w^2/2))
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (by unfold dualPay;nlinarith [sq_nonneg (g y-w)])

theorem dualPay_gauss {g : Y → ℝ} (mg : Measurable g) (Q : Measure Y)
    [IsProbabilityMeasure Q] :
    Integrable (fun p => Real.exp (dualPay p.2 (g p.1))) (Q.prod standardG) ∧
    (∫ p, Real.exp (dualPay p.2 (g p.1)) ∂Q.prod standardG) = 1 := by
  have hm : Measurable (fun p : Y × ℝ => Real.exp (dualPay p.2 (g p.1))) := by
    unfold dualPay;fun_prop
  have hi : Integrable (fun p => Real.exp (dualPay p.2 (g p.1))) (Q.prod standardG) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun y => (standardG_tilt (g y)).1,?_⟩
    simp only [dualPay,Real.norm_of_nonneg (Real.exp_pos _).le,fun y => (standardG_tilt (g y)).2]
    exact integrable_const _
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  simp only [dualPay,fun y => (standardG_tilt (g y)).2,integral_const,probReal_univ,one_smul]

end
end V8.RealModel
