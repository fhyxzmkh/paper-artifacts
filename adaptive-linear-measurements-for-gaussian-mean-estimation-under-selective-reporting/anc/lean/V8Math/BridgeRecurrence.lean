import V8Math.BridgeBudget

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

theorem D0_upper {a : ℝ} (h : 0 < b.t-a*b.h) :
    b.D 0 a ≤ b.c*phi b.t/(b.t-a*b.h) := by
  have hu := b.D_nonneg 1 a
  rw [b.D_first] at hu
  rw [le_div_iff₀ h,mul_comm]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hu b.hp)

theorem D_succ_upper (j : ℕ) {a : ℝ} (h : 0 < b.t-a*b.h) :
    b.D (j+1) a ≤ ((j:ℝ)+1)*b.h*b.D j a/(b.t-a*b.h) := by
  have hu := b.D_nonneg (j+2) a
  rw [b.D_next] at hu
  rw [le_div_iff₀ h]
  apply le_of_mul_le_mul_left _ b.hp
  linarith only [hu]

theorem D1_upper {a : ℝ} (h : 0 < b.t-a*b.h) :
    b.D 1 a ≤ b.c*b.h*phi b.t/(b.t-a*b.h)^2 := by
  apply (b.D_succ_upper 0 h).trans
  norm_num
  apply (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (b.D0_upper h) b.hp.le) h.le).trans_eq
  field_simp

theorem D2_upper {a : ℝ} (h : 0 < b.t-a*b.h) :
    b.D 2 a ≤ 2*b.c*b.h^2*phi b.t/(b.t-a*b.h)^3 := by
  apply (b.D_succ_upper 1 h).trans
  norm_num
  apply (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (b.D1_upper h) (by linarith [b.hp] : 0 ≤ 2*b.h)) h.le).trans_eq
  field_simp

theorem oddD_gap (j : ℕ) : b.oddD j 1 ≤ 2*b.D (j+1) 1 := by
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope (b.D j) (b.D (j+1))
    (by norm_num : (-1:ℝ) < 1) (fun x _ => (b.D_deriv j x).continuousAt.continuousWithinAt)
    (fun x _ => b.D_deriv j x)
  have h := b.D_mono (j+1) hx.2.le
  rw [e,div_le_iff₀ (by norm_num : (0:ℝ) < 1- -1)] at h
  unfold oddD
  linarith

end TailBridge

end
end V8.RealModel
