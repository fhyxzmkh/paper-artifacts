import Faces
import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
open Paper Sprint
namespace Positive
variable {T : ℕ}

def repairC (v r : Row T → ℝ) := 1 + ∑ x, |r x - v x|
def repair (B v r : Row T → ℝ) (θ : ℝ) (x : Row T) :=
  (B x + |r x - v x| + θ * r x) / repairC v r

lemma rev_zero (a : Row T → ℝ) (ha : ∀ x, a (neg x) = -a x) : ∑ x, a x = 0 := by
  have g := sum_neg a
  simp only [ha,Finset.sum_neg_distrib] at g
  linarith

theorem prior_repair (B v r : Row T → ℝ) (hm : ∑ x, B x = 1)
    (hb : ∀ x, B (neg x) = B x) (hv : ∀ x, v (neg x) = -v x)
    (hr : ∀ x, r (neg x) = -r x) (hdom : ∀ x, |v x| ≤ B x)
    (θ : ℝ) (ht : |θ| ≤ 1) :
    (∀ x, 0 ≤ repair B v r θ x) ∧
    (∑ x, repair B v r θ x) = 1 ∧
    (∀ t, ∑ x, repair B v r θ x * sign (x t) =
      θ * (∑ x, r x * sign (x t)) / repairC v r) := by
  have hc : 0 < repairC v r := by unfold repairC;positivity
  have e (x : Row T) : B (neg x)+|r (neg x)-v (neg x)| = B x+|r x-v x| := by
    rw [hb,hv,hr,neg_sub_neg,abs_sub_comm]
  refine ⟨?_,?_,?_⟩
  · intro x
    apply div_nonneg _ hc.le
    have hh : |θ*r x| ≤ |r x| := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right ht (abs_nonneg _)).trans_eq (one_mul _)
    have m : |r x| ≤ B x+|r x-v x| := by
      simpa only [add_sub_cancel,add_sub_cancel_left,add_sub_assoc,add_comm (v x),sub_add_cancel] using (abs_add_le (v x) (r x-v x)).trans
        (add_le_add (hdom x) le_rfl)
    linarith [(abs_le.mp (hh.trans m)).1]
  · simp only [repair,← Finset.sum_div,Finset.sum_add_distrib,hm,← Finset.mul_sum,rev_zero r hr,
      mul_zero,add_zero]
    exact div_self hc.ne'
  · intro t
    have g := rev_zero (fun x => (B x+|r x-v x|)*sign (x t)) (by intro x;rw [e,neg_s,mul_neg])
    simp only [repair,div_mul_eq_mul_div,← Finset.sum_div]
    congr 1
    rw [Finset.mul_sum]
    calc
      _ = ∑ x, ((B x+|r x-v x|)*sign (x t)+θ*(r x*sign (x t))) :=
        Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [Finset.sum_add_distrib,g,zero_add]

theorem repair_error (v r : Row T → ℝ) (t : Fin T) :
    |(∑ x, r x * sign (x t)) - ∑ x, v x * sign (x t)| ≤ repairC v r - 1 := by
  rw [← Finset.sum_sub_distrib,repairC,add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  exact Finset.sum_congr rfl fun x _ => by rw [← sub_mul,abs_mul,absS,mul_one]

#print axioms prior_repair
#print axioms repair_error
end Positive
