import BlockLaw
open MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped ENNReal
namespace Polar
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local notation "γ" => stdGaussian E
local notation "Γ" => Measure.prod (stdGaussian E) (stdGaussian E)
open scoped Classical

def charge (q : Policy E) (j : ℕ) (x : E) : ℝ := if probeAt q j x = 0 then 0 else 1
def spent (q : Policy E) (n : ℕ) (x : E) : ℝ := ∑ j ∈ Finset.range n, charge q j x

lemma spend_mono (q : Policy E) (x : E) {s t : ℕ} (h : s ≤ t) :
    spent q s x ≤ spent q t x :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun i _ _ => by unfold charge;split <;> norm_num)

lemma charge_int (q : Policy E) (j : ℕ) : Integrable (charge q j) γ := by
  have h : Measurable (probeAt q j) := (q.meas j).comp (play q j).mhist
  have m : Measurable (charge q j) := Measurable.ite (measurableSet_eq_fun h measurable_const)
    measurable_const measurable_const
  apply (integrable_const (1:ℝ)).mono' m.aestronglyMeasurable
  filter_upwards with x
  unfold charge
  split <;> simp

theorem paid_energy (q : Policy E) (n : ℕ) :
    (∫ x, ‖est (play q n) x‖^2 ∂γ) ≤ ∫ x, spent q n x ∂γ := by
  induction n with
  | zero => simp [play,est,initial,spent]
  | succ n ih =>
    have hi : Integrable (spent q n) γ :=
      integrable_finsetSum _ (fun j _ => charge_int q j)
    have eq (x : E) : spent q (n+1) x = spent q n x + charge q n x := Finset.sum_range_succ _ _
    simp_rw [eq]
    rw [integral_add hi (charge_int q n),play]
    refine (energy_increment (play q n) (q.query n) (q.meas n)).le.trans ?_
    refine add_le_add ih (integral_mono_of_nonneg ?_ (charge_int q n) ?_)
    · filter_upwards with x; split <;> norm_num
    · filter_upwards with x
      unfold charge probeAt
      by_cases he : q.query n ((play q n).hist x) = 0
      · simp [he]
      · rw [ite_eq_right he]
        split <;> norm_num

lemma paid_bound {q : Policy E} {t : ℕ} {k : ℝ} (h : ∀ x, spent q t x ≤ k) :
    (∫ x, ‖est (play q t) x‖^2 ∂γ) ≤ k := by
  have hi : Integrable (spent q t) γ :=
    integrable_finsetSum _ (fun j _ => charge_int q j)
  apply (paid_energy q t).trans
  simpa using integral_mono hi (integrable_const k) h

theorem jump_paid {q : Policy E} {s t : ℕ} (hst : s ≤ t) (x : E) :
    (∫ w, ‖jump q s t x w‖^2 ∂γ) ≤ spent q t x := by
  exact (integral_mono (jump_sq q hst x).1 (est_sq_int (play (frozen q x) t))
    (fun w => pow_le_pow_left₀ (norm_nonneg _) (jump_le q hst x w) _)).trans
      (paid_bound (fun _ => le_rfl))

end
end Polar

#print axioms Polar.spend_mono
#print axioms Polar.charge_int
#print axioms Polar.paid_energy
#print axioms Polar.paid_bound
#print axioms Polar.jump_paid
