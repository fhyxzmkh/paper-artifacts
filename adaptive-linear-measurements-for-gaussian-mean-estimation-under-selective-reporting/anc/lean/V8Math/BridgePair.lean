import V8Math.BridgeDeriv

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

def evenD (j : ℕ) (a : ℝ) := b.D j a + b.D j (-a)
def oddD (j : ℕ) (a : ℝ) := b.D j a - b.D j (-a)

theorem evenD_deriv (j : ℕ) (a : ℝ) :
    HasDerivAt (b.evenD j) (b.oddD (j+1) a) a := by
  simpa only [Function.comp_def,mul_neg,mul_one,sub_eq_add_neg,oddD,evenD] using!
    (b.D_deriv j a).add ((b.D_deriv j (-a)).comp a (hasDerivAt_id' a).neg)

theorem oddD_deriv (j : ℕ) (a : ℝ) :
    HasDerivAt (b.oddD j) (b.evenD (j+1) a) a := by
  simpa only [Function.comp_def,mul_neg,mul_one,sub_neg_eq_add,oddD,evenD] using!
    (b.D_deriv j a).sub ((b.D_deriv j (-a)).comp a (hasDerivAt_id' a).neg)

theorem oddD_ge (j : ℕ) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ b.oddD j a :=
  sub_nonneg.mpr (b.D_mono j (neg_le_self ha))

theorem oddD_abs (j : ℕ) (a : ℝ) : |b.oddD j a| = b.oddD j |a| := by
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg (b.oddD_ge j h),abs_of_nonneg h]
  · rw [abs_of_nonpos h,abs_of_nonpos (show b.oddD j a ≤ 0 from
      sub_nonpos.mpr (b.D_mono j (show a ≤ -a by linarith)))]
    simp [oddD]

theorem evenD_abs (j : ℕ) (a : ℝ) : b.evenD j |a| = b.evenD j a := by
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h]
  · simp [abs_of_nonpos h,evenD,add_comm]

theorem evenD_ge (j : ℕ) (a : ℝ) : 0 ≤ b.evenD j a :=
  add_nonneg (b.D_nonneg j _) (b.D_nonneg j _)

theorem oddD_mono (j : ℕ) : Monotone (b.oddD j) :=
  fun _ _ h => sub_le_sub (b.D_mono j h) (b.D_mono j (neg_le_neg h))

theorem evenD_mono (j : ℕ) : MonotoneOn (b.evenD j) (Ici 0) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (fun x _ => (b.evenD_deriv j x).continuousAt.continuousWithinAt)
    (fun x _ => (b.evenD_deriv j x).hasDerivWithinAt)
    (fun _ hx => b.oddD_ge (j+1) (interior_subset hx))

theorem evenD_low (j : ℕ) (a : ℝ) : 2*b.D j 0 ≤ b.evenD j a := by
  have h := b.evenD_mono j (show (0:ℝ) ∈ Ici (0:ℝ) by simp) (show |a| ∈ Ici (0:ℝ) from mem_Ici.mpr (abs_nonneg a)) (abs_nonneg a)
  rw [b.evenD_abs,evenD,neg_zero,← two_mul] at h
  exact h

theorem evenD_high (j : ℕ) {a : ℝ} (ha : |a| ≤ 1) : b.evenD j a ≤ b.evenD j 1 := by
  rw [← b.evenD_abs j a]
  exact b.evenD_mono j (mem_Ici.mpr (abs_nonneg a)) (mem_Ici.mpr zero_le_one) ha

theorem evenD_gap (j : ℕ) :
    b.evenD j 1 - 2*b.D j 0 ≤ b.oddD (j+1) 1 := by
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope (b.evenD j) (b.oddD (j+1)) zero_lt_one
    (fun x _ => (b.evenD_deriv j x).continuousAt.continuousWithinAt) (fun x _ => b.evenD_deriv j x)
  have h := b.oddD_mono (j+1) hx.2.le
  rw [e,sub_zero,div_one,show b.evenD j 0 = 2*b.D j 0 by simp [evenD,two_mul]] at h
  exact h

end TailBridge

end
end V8.RealModel
