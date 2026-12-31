import V8Math.BridgeGrowth

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

theorem pair_right_bound {a x : ℝ} (ha : |a| ≤ 2) (hx : b.t ≤ x) :
    |b.weight a x| + |b.change a x| ≤ b.cap a * exp ((2*b.h+1)*|x|) := by
  have hp := b.tp.trans_le hx
  have hs : 0 ≤ b.excess x := mul_nonneg b.hp.le (sub_nonneg.mpr hx)
  have he : b.excess x ≤ b.h*x := mul_le_mul_of_nonneg_left (sub_le_self _ b.tp.le) b.hp.le
  have hw : a*b.excess x ≤ 2*b.h*x := by
    rw [mul_assoc]
    exact mul_le_mul ((le_abs_self a).trans ha) he hs (by norm_num)
  have h1 : 1+b.excess x ≤ b.cap a*exp x := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (b.cap_ge _) (exp_pos _).le)
    have hi := add_one_le_exp x
    nlinarith only [he,hp,hi,b.hp,mul_le_mul_of_nonneg_left hi b.hp.le]
  rw [b.change_right a hx,b.weight_right a hx,abs_mul,abs_of_nonneg hs,abs_of_pos (exp_pos _),
    ← one_add_mul,abs_of_pos hp,add_mul (2*b.h),one_mul,exp_add,mul_comm (exp (2*b.h*x)),← mul_assoc]
  exact mul_le_mul h1 (exp_le_exp.mpr hw) (exp_pos _).le (mul_pos (b.cap_pos a) (exp_pos x)).le

theorem pair_bound {a : ℝ} (ha : |a| ≤ 2) (x : ℝ) :
    |b.weight a x| + |b.change a x| ≤ b.cap a * exp ((2*b.h+1)*|x|) := by
  rcases le_total x (-b.t) with h|h
  · have hu := b.pair_right_bound (a := -a) (by rwa [abs_neg]) (le_neg.mpr h)
    rwa [b.weight_neg,b.change_neg,neg_neg,abs_neg,b.cap_even,abs_neg] at hu
  rcases le_total b.t x with g|g
  · exact b.pair_right_bound ha g
  apply (b.pair_center_bound a (abs_le.mpr ⟨h,g⟩)).trans
  have := b.hp
  exact le_mul_of_one_le_right (b.cap_pos a).le (one_le_exp_iff.mpr (by positivity))

theorem uniform_pair : ∃ K : ℝ, 0 ≤ K ∧ ∀ a, |a| ≤ 2 → ∀ x,
    |b.weight a x| + |b.change a x| ≤ K * exp ((2*b.h+1)*|x|) := by
  obtain ⟨K,hp,hk⟩ := b.cap_bound
  exact ⟨K,hp,fun a ha x => (b.pair_bound ha x).trans
    (mul_le_mul_of_nonneg_right (hk a ha) (exp_pos _).le)⟩

end TailBridge

end
end V8.RealModel
