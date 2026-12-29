import QuarterLaw
import Mathlib.MeasureTheory.Function.JacobianOneDim
open Real MeasureTheory Set
namespace Polar
noncomputable section

lemma qx_d (s : ℝ) : HasDerivAt qx (2/(√(1+s^2))^3) s := by
  have dr := (((hasDerivAt_id' s).pow 2).const_add 1).sqrt (by dsimp; positivity)
  have h := ((hasDerivAt_id' s).const_mul 2).div dr (by dsimp; positivity)
  convert h using 1
  · rfl
  norm_num [Pi.pow_apply]
  field_simp
  nlinarith [sq_sqrt (by positivity : 0 ≤ 1+s^2)]

lemma qx_inv {s : ℝ} (hs : 0 < s) :
    qx s / √(4 - qx s ^ 2) = s := by
  have e : √(4 - qx s ^ 2) = 2/√(1+s^2) := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    unfold qx
    field_simp
    nlinarith [sq_sqrt (by positivity : 0 ≤ 1+s^2)]
  rw [e,qx]
  field_simp

lemma qx_img : qx '' Ioi 0 = Ioo 0 2 := by
  ext x
  constructor
  · rintro ⟨s,hs,rfl⟩
    have h : 0 < s := hs
    unfold qx
    refine ⟨by positivity,?_⟩
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [sq_sqrt (by positivity : 0 ≤ 1+s^2),sqrt_nonneg (1+s^2)]
  · rintro ⟨h1,h2⟩
    have hp : 0 < 4-x^2 := by nlinarith
    let s := x / √(4-x^2)
    have hs : 0 < s := by unfold s;positivity
    refine ⟨s,hs,?_⟩
    have e : √(1+s^2) = 2/√(4-x^2) := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
      unfold s
      field_simp
      nlinarith [sq_sqrt hp.le]
    rw [qx,e]
    unfold s
    field_simp

theorem quarter_density (f : ℝ → ℝ) :
    qc f = ∫ x in Ioo (0:ℝ) 2, √(4-x^2)/π * f x := by
  have inj : InjOn qx (Ioi 0) := by
    intro x hx y hy h
    rw [← qx_inv hx,h,qx_inv hy]
  rw [← qx_img,integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi (fun s _ => (qx_d s).hasDerivWithinAt) inj]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have h : 0 < s := hs
  have e : √(4 - qx s ^ 2) = 2/√(1+s^2) := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    unfold qx
    field_simp
    nlinarith [sq_sqrt (by positivity : 0 ≤ 1+s^2)]
  rw [e,smul_eq_mul,abs_of_pos (by positivity),qw]
  have h4 : √(1+s^2)^4 = (1+s^2)^2 := by rw [show (4:ℕ)=2*2 from rfl,pow_mul,
    sq_sqrt (by positivity : 0 ≤ 1+s^2)]
  field_simp
  rw [h4]
  ring

end
end Polar

#print axioms Polar.qx_d
#print axioms Polar.qx_inv
#print axioms Polar.qx_img
#print axioms Polar.quarter_density
