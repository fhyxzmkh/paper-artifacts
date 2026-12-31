import V8Math.BridgeTailSpeed
import V8Math.DecayPower

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

variable {b} {a l : ℝ} (hs : b.Safe l)

theorem score_neg (b : TailBridge) (a x : ℝ) : b.score a (-x) = -b.score (-a) x := by
  rw [score,b.change_neg,b.weight_neg,neg_div,score]

include hs

theorem Safe.pdf_decay (ha : |a| ≤ 1) : ∃ K, DecayBound K (b.pdf a) := by
  obtain ⟨C,hC,hc⟩ := b.uniform_pair
  refine ⟨expBudget (b.c*C) (2*b.h+1),fun x => ?_⟩
  rw [abs_of_pos (hs.pdf_pos ha x)]
  apply le_trans _ (expBudget_bound (mul_nonneg b.cp.le hC) x)
  unfold pdf rel
  rw [mul_assoc b.c C]
  apply mul_le_mul_of_nonneg_right _ (phi_pos x).le
  apply mul_le_mul_of_nonneg_left _ b.cp.le
  exact (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans
    (hc a (by linarith) x))

theorem Safe.power_int (ha : |a| ≤ 1) (n : ℕ) :
    Integrable (fun x => x^n) (b.law a) := by
  obtain ⟨K,hK⟩ := hs.pdf_decay ha
  rw [b.density_eq,integrable_withDensity_iff (b.pdf_meas a).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [fun x => ENNReal.toReal_ofReal (hs.pdf_pos ha x).le]
  exact hK.pow_int (b.pdf_meas a) n

theorem Safe.id_lp (ha : |a| ≤ 1) : MemLp (fun x => x) 2 (b.law a) :=
  (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr (hs.power_int ha 2)

theorem Safe.space_lp (ha : |a| ≤ 1) : MemLp (b.space a) 2 (b.law a) := by
  let _ := hs.prob ha
  apply ((hs.id_lp ha).norm.add (memLp_const b.h)).mono
    (b.space_meas a).aestronglyMeasurable
  filter_upwards with x
  simp only [Pi.add_apply,Real.norm_eq_abs]
  exact (hs.space_abs ha x).trans (le_abs_self _)

theorem Safe.speed_lp (ha : |a| ≤ 1) (ht : b.h ≤ b.t) :
    MemLp (b.speed a) 2 (b.law a) := by
  let _ := hs.prob ha
  have hc : Continuous (b.speed a) :=
    (b.flux_cont a).div (b.pdf_cont a) (fun x => (hs.pdf_pos ha x).ne')
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -b.t) (b := b.t)).exists_bound_of_continuousOn
    hc.continuousOn
  apply MemLp.of_bound hc.aestronglyMeasurable (max C b.h)
  filter_upwards with x
  rcases le_total x (-b.t) with h|h
  · have hy := le_neg.mpr h
    rw [← neg_neg x,b.speed_neg,Real.norm_of_nonneg (b.speed_tail_ge _ hy)]
    exact (b.speed_limit_tail ht ((neg_le_abs a).trans ha) hy).trans (le_max_right _ _)
  rcases le_total b.t x with g|g
  · rw [Real.norm_of_nonneg (b.speed_tail_ge _ g)]
    exact (b.speed_limit_tail ht ((le_abs_self a).trans ha) g).trans (le_max_right _ _)
  exact (hC x ⟨h,g⟩).trans (le_max_left _ _)

end TailBridge

end
end V8.RealModel
