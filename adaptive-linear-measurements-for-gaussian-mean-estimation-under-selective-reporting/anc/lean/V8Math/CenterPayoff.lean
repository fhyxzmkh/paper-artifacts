import V8Math.CenterTests

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {X : Type} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
  {H f : X → ℝ} {u w a s : ℝ}

theorem dual_loss_identity (hf : MemLp f 2 P) (hh : MemLp H 2 P)
    (hz : (∫ x, H x ∂P) = 0) (hs : s^2 = 1) (u w : ℝ) :
    (∫ x, ((u+w)*f x-(s*u+w*H x))^2 ∂P) =
      u^2+w^2*(∫ x, H x^2 ∂P)-
      2*(u+w)*(u*(∫ x, dualPay s (f x) ∂P)+w*(∫ x, dualPay (H x) (f x) ∂P)) := by
  have h1 : Integrable (fun x => dualPay s (f x)) P := dualPay_int (memLp_const _) hf
  have h2 := dualPay_int hh hf
  have h3 : Integrable (fun x => u^2+w^2*H x^2) P :=
    (integrable_const _).add (hh.integrable_sq.const_mul _)
  have h4 : Integrable (fun x => u*dualPay s (f x)+w*dualPay (H x) (f x)) P :=
    (h1.const_mul _).add (h2.const_mul _)
  have h5 := (hh.integrable (by norm_num)).const_mul (2*s*u*w)
  have he (x) : ((u+w)*f x-(s*u+w*H x))^2 =
      ((u^2+w^2*H x^2)-2*(u+w)*(u*dualPay s (f x)+w*dualPay (H x) (f x)))+
      (2*s*u*w)*H x := by
    unfold dualPay
    linear_combination u^2*hs
  simp_rw [he]
  rw [integral_add (h3.sub' (h4.const_mul _)) h5,integral_sub h3 (h4.const_mul _),
    integral_add (integrable_const _) (hh.integrable_sq.const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul,
    integral_const_mul,integral_add (h1.const_mul _) (h2.const_mul _),
    integral_const_mul,integral_const_mul,hz,mul_zero,add_zero]

theorem dual_loss_lower (hf : MemLp f 2 P) (hh : MemLp H 2 P)
    (hz : (∫ x, H x ∂P) = 0) (hs : s^2 = 1) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hv : 1-u^2 ≤ ∫ x, H x^2 ∂P) (hd : (∫ x, dualPay (H x) (f x) ∂P) ≤ a) :
    u^2+w^2*(1-u^2)-2*(u+w)*(u*(∫ x, dualPay s (f x) ∂P)+w*a) ≤
      ∫ x, ((u+w)*f x-(s*u+w*H x))^2 ∂P := by
  rw [dual_loss_identity hf hh hz hs]
  exact sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv (sq_nonneg w)))
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd hw)) (by positivity))

end
end V8.RealModel
