import Probes
import Rounds

namespace Polar
open Real Filter Topology
noncomputable section

/-- Number of rows consumed by one active batch in Section 4.3. -/
def takeRows (n t m : ℕ) : ℕ := if n < 2*t then 0 else (n/t)*m

def remaining (p t m : ℕ) : ℕ → ℕ
  | 0 => p
  | b+1 => remaining p t m b - takeRows (remaining p t m b) t m

def used (p t m : ℕ) : ℕ → ℕ
  | 0 => 0
  | b+1 => used p t m b + takeRows (remaining p t m b) t m * t

theorem rows_fit {t m : ℕ} (ht : 0 < t) (hm : m ≤ t) (n : ℕ) :
    takeRows n t m ≤ n := by
  unfold takeRows
  split
  · omega
  · exact (active_stage n t m ht (by omega) hm).1

theorem total_cost {p t m : ℕ} (ht : 0 < t) (hm : m ≤ t) (b : ℕ) :
    used p t m b + remaining p t m b * t = p*t := by
  induction b with
  | zero => simp [used, remaining]
  | succ b ih =>
    rw [used, remaining, Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (rows_fit ht hm _)]
    exact ih

theorem remaining_bound {p t m : ℕ} (ht : 0 < t) (hm : m ≤ t) (b : ℕ) :
    (remaining p t m b : ℝ) ≤ 2*t + exp (-(m:ℝ)/(2*t)) ^ b * p := by
  let q := exp (-(m:ℝ)/(2*t))
  have h0 : 0 < q := exp_pos _
  have h1 : q ≤ 1 := exp_le_one_iff.mpr (by
    rw [neg_div]
    exact neg_nonpos.mpr (by positivity))
  have h2 : 1 - (m:ℝ)/(2*t) ≤ q := by
    unfold q
    convert add_one_le_exp (-(m:ℝ)/(2*t)) using 1
    ring
  induction b with
  | zero => simp [remaining]
  | succ b ih =>
    let n := remaining p t m b
    rw [remaining]
    change ((n - takeRows n t m:ℕ):ℝ) ≤ 2*t + q^(b+1)*p
    by_cases h : n < 2*t
    · have hh : (n:ℝ) < 2*t := by exact_mod_cast h
      have hl : ((n - takeRows n t m:ℕ):ℝ) ≤ n := by exact_mod_cast (Nat.sub_le n _)
      exact hl.trans (hh.le.trans (le_add_of_nonneg_right (by positivity)))
    have hn : 2*t ≤ n := le_of_not_gt h
    have hw : (n:ℝ)*m ≤ 2*((n/t*m:ℕ):ℝ)*t := by
      exact_mod_cast (active_stage n t m ht hn hm).2
    have hx : (n:ℝ) - ((n/t*m:ℕ):ℝ) ≤ (1 - (m:ℝ)/(2*t))*n := by
      have hp : (0:ℝ) < t := by exact_mod_cast ht
      rw [sub_mul, one_mul, sub_le_sub_iff_left, div_mul_eq_mul_div,
        div_le_iff₀ (by positivity)]
      linarith
    rw [Nat.cast_sub (rows_fit ht hm n), takeRows, ite_eq_right h]
    apply hx.trans
    apply (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg n)).trans
    apply (mul_le_mul_of_nonneg_left ih h0.le).trans
    change q * (2*t + q^b * p) ≤ 2*t + q^(b+1)*p
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right h1 (show (0:ℝ) ≤ 2*t by positivity)]

theorem partial_width {p t m : ℕ} (ht : 0 < t) (hm : m ≤ t) (b : ℕ) :
    used p t m b ≤ p*t :=
  (Nat.le_add_right _ _).trans_eq (total_cost ht hm b)

end
end Polar

#print axioms Polar.rows_fit
#print axioms Polar.total_cost
#print axioms Polar.remaining_bound
#print axioms Polar.partial_width
