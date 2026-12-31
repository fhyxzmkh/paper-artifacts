import V8Math.BridgeSpatial

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

variable {b} {a l : ℝ} (hs : b.Safe l)
include hs

theorem Safe.space_decay (ha : |a| ≤ 1) :
    ∃ K, DecayBound K (fun x => b.space a x*b.pdf a x) := by
  obtain ⟨C,hC,hc⟩ := b.uniform_pair
  refine ⟨expBudget ((1+b.h)*(b.c*C)) (2*b.h+1+1),fun x => ?_⟩
  rw [abs_mul,abs_of_pos (hs.pdf_pos ha x)]
  apply le_trans _ (expBudget_plus (mul_nonneg b.cp.le hC) b.hp.le x)
  rw [mul_assoc (|x|+b.h)]
  apply mul_le_mul (hs.space_abs ha x) _ (hs.pdf_pos ha x).le (add_nonneg (abs_nonneg _) b.hp.le)
  unfold pdf rel
  rw [mul_assoc b.c C]
  apply mul_le_mul_of_nonneg_right _ (phi_pos x).le
  apply mul_le_mul_of_nonneg_left _ b.cp.le
  exact (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans
    (hc a (by linarith) x))

theorem Safe.pdf_derivative (ha : |a| ≤ 1) :
    DecayDerivative (b.pdf a) (fun x => b.space a x*b.pdf a x) := by
  refine ⟨b.pdf_cont _,(b.space_meas a).mul (b.pdf_meas a),fun x =>
    hs.space_deriv ha (b.weight_right_deriv a x),?_,hs.space_decay ha⟩
  filter_upwards [b.weight_full_deriv a] with x hx
  exact hasDerivWithinAt_univ.mp (hs.space_deriv ha hx.hasDerivWithinAt)

theorem Safe.slide (ha : |a| ≤ 1) (d : ℝ) :
    PathField 0 (pathShift (b.pdf a) d) (fun x => d*b.space a x*b.pdf a x) volume := by
  simp_rw [mul_assoc d]
  exact (hs.pdf_derivative ha).translate (b.pdf_int a) d

theorem Safe.mean_space (ha : |a| ≤ 1) : (∫ x, b.space a x ∂b.law a) = 0 := by
  have h := (hs.slide ha 1).integral.2
  have he (t : ℝ) : (∫ x, pathShift (b.pdf a) 1 t x) = ∫ x, b.pdf a x :=
    integral_add_right_eq_self _ _
  simp_rw [he,one_mul] at h
  have ee : (∫ x, b.space a x ∂b.law a) = ∫ x, b.space a x*b.pdf a x :=
    (hs.density ha).expect measurable_id (b.space_meas a)
  exact ee.trans (h.unique (hasDerivAt_const _ _))

end TailBridge

end
end V8.RealModel
