import Projection
import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Paper Sprint
namespace Positive
variable {T : ℕ}

/-- The positive-part bound for a finite posterior with likelihood ratios at most R. -/
theorem envelope {I : Type} [Fintype I] (u f z : I → ℝ) (a R c : ℝ)
    (hu : ∀ x, 0 ≤ u x) (hm : ∑ x, u x = 1)
    (hz : ∑ x, u x * z x = 0) (hf : ∑ x, u x * f x = 1)
    (hlo : ∀ x, a ≤ f x) (hhi : ∀ x, f x ≤ a*R) :
    ∑ x, u x * (f x * z x) ≤
     c + a * ((R-1) * (∑ x, u x * max (z x-c) 0) - c) := by
  have g (x : I) : u x * (f x * z x) ≤
      c * (u x * f x) + a * (u x * z x) - a*c*u x +
      (a*(R-1)) * (u x * max (z x-c) 0) := by
    rcases le_total (z x-c) 0 with h|h
    · rw [max_eq_right h]
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (hu x)
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hlo x)) h)]
    · rw [max_eq_left h]
      nlinarith only [mul_nonneg (hu x) (mul_nonneg (sub_nonneg.mpr (hhi x)) h)]
  refine (Finset.sum_le_sum (s:=Finset.univ) fun x _ => g x).trans_eq ?_
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hf,hm,hz]
  ring

/-- The normalized projected score averaged over input and report. -/
theorem projected_gain (Q : Channel T) {μ : Fin T → ℝ} (hc : Calibrated Q μ)
    (H : Fin T → Fin T → ℝ) (a : Fin T → ℝ) :
    (∑ x : Row T, ∑ y, Q.weight x y * ∑ i, a i * sign (x i) * ip (H i) (signs y)) =
      (Fintype.card (Row T) : ℝ) * ∑ i, a i * H i i * μ i := by
  have e (x : Row T) (i j : Fin T) :
      (∑ y, Q.weight x y * (a i * sign (x i) * (H i j * sign (y j)))) =
      (a i * H i j * μ j) * (sign (x i) * sign (x j)) := by
    calc
      _ = (a i * sign (x i) * H i j) * ∑ y, Q.weight x y * sign (y j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [(hc j).2];ring
  have g (x : Row T) : (∑ y, Q.weight x y * ∑ i, a i * sign (x i) * ip (H i) (signs y)) =
      ∑ i, ∑ j, (a i * H i j * μ j) * (sign (x i) * sign (x j)) := by
    simp only [ip,signs,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => e x i j
  simp_rw [g]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,sign2,mul_ite,mul_zero,Fintype.sum_ite_eq]
  ring

#print axioms envelope
#print axioms projected_gain
end Positive
