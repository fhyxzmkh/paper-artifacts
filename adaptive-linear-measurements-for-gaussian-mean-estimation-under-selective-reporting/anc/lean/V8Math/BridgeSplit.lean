import V8Math.BridgeRegular

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

theorem pair_split {f : ℝ → ℝ} (hf : Integrable f) :
    (∫ x, f x) = (∫ x in Ioi (0:ℝ), f x)+(∫ x in Ioi (0:ℝ), f (-x)) := by
  rw [integral_comp_neg_Ioi,neg_zero,← integral_add_compl
    (measurableSet_Ioi (a := (0:ℝ))) hf,compl_Ioi]

theorem positive_split {f : ℝ → ℝ} (hf : Integrable f) :
    (∫ x in Ioi (0:ℝ), f x) =
      (∫ x in Ioc 0 b.t, f x)+(∫ x in Ioi b.t, f x) := by
  rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hf.integrableOn
    hf.integrableOn,Ioc_union_Ioi_eq_Ioi b.tp.le]

theorem central_split {f : ℝ → ℝ} (hf : Integrable f) :
    (∫ x, f x) = (∫ x in Icc (-b.t) b.t, f x) +
      ((∫ x in Ioi b.t, f x)+(∫ x in Ioi b.t, f (-x))) := by
  have hd : Disjoint (Iic (-b.t)) (Ioi b.t) :=
    disjoint_left.mpr fun _ hx hy => by
      linarith [mem_Iic.mp hx,mem_Ioi.mp hy,b.tp]
  have hc : (Iic (-b.t) ∪ Ioi b.t)ᶜ = Ioc (-b.t) b.t := by ext; simp
  have h := integral_add_compl (measurableSet_Iic.union measurableSet_Ioi :
    MeasurableSet (Iic (-b.t) ∪ Ioi b.t)) hf
  rw [hc,setIntegral_union hd measurableSet_Ioi hf.integrableOn hf.integrableOn] at h
  rw [integral_comp_neg_Ioi,integral_Icc_eq_integral_Ioc]
  linarith only [h]

variable {b} {a l : ℝ} (hs : b.Safe l)
include hs

theorem Safe.real_expect (ha : |a| ≤ 1) {g : ℝ → ℝ} (mg : Measurable g) :
    (∫ x, g x ∂b.law a) = ∫ x, g x*b.pdf a x :=
  (hs.density ha).expect measurable_id mg

theorem Safe.real_int (ha : |a| ≤ 1) {g : ℝ → ℝ} (mg : Measurable g)
    (hi : Integrable g (b.law a)) : Integrable (fun x => g x*b.pdf a x) :=
  (density_change_variables measurable_id (hs.density ha) mg hi).1

theorem Safe.energy (ha : |a| ≤ 1) {g : ℝ → ℝ} (mg : Measurable g)
    (hg : MemLp g 2 (b.law a)) :
    (∫ x, g x^2 ∂b.law a) = (∫ x in Icc (-b.t) b.t, g x^2*b.pdf a x) +
      ((∫ x in Ioi b.t, g x^2*b.pdf a x)+(∫ x in Ioi b.t, g (-x)^2*b.pdf a (-x))) := by
  rw [hs.real_expect ha (mg.pow_const 2)]
  exact b.central_split (hs.real_int ha (mg.pow_const 2) hg.integrable_sq)

end TailBridge

end
end V8.RealModel
