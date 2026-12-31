import V8Math.BridgeNorm

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

variable {b} {l a : ℝ} (hs : b.Safe l)
include hs

theorem Safe.score_right (ha : |a| ≤ 1) {x : ℝ} (hx : b.t ≤ x) :
    b.score a x = b.excess x := by
  rw [score,b.change_right a hx,mul_div_cancel_right₀ _ (hs.positive ha x).ne']

theorem Safe.score_left (ha : |a| ≤ 1) {x : ℝ} (hx : x ≤ -b.t) :
    b.score a x = -b.excess (-x) := by
  have h := hs.score_right (a := -a) (by rwa [abs_neg]) (le_neg.mpr hx)
  rw [b.score_neg,neg_neg] at h
  rw [← h,neg_neg]

theorem Safe.score_lp (ha : |a| ≤ 1) : MemLp (b.score a) 2 (b.law a) := by
  let _ := hs.prob ha
  have hc : Continuous (b.score a) :=
    (b.change_cont a).div (b.weight_cont a) (fun x => (hs.positive ha x).ne')
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -b.t) (b := b.t)).exists_bound_of_continuousOn
    hc.continuousOn
  apply ((memLp_const |C|).add ((hs.id_lp ha).norm.const_mul b.h)).mono
    hc.aestronglyMeasurable
  filter_upwards with x
  simp only [Pi.add_apply,Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  have hh (u : ℝ) (hu : b.t ≤ u) : |b.excess u| ≤ |C|+b.h* |u| := by
    rw [excess,abs_of_nonneg (mul_nonneg b.hp.le (sub_nonneg.mpr hu))]
    exact (mul_le_mul_of_nonneg_left ((sub_le_self _ b.tp.le).trans (le_abs_self _)) b.hp.le).trans
      (le_add_of_nonneg_left (abs_nonneg _))
  rcases le_total x (-b.t) with h|h
  · rw [hs.score_left ha h,abs_neg]
    simpa only [abs_neg] using hh (-x) (le_neg.mpr h)
  rcases le_total b.t x with g|g
  · rw [hs.score_right ha g]
    exact hh _ g
  have hu := hC x ⟨h,g⟩
  rw [Real.norm_eq_abs] at hu
  exact (hu.trans (le_abs_self _)).trans (le_add_of_nonneg_right (mul_nonneg b.hp.le (abs_nonneg _)))

end TailBridge

end
end V8.RealModel
