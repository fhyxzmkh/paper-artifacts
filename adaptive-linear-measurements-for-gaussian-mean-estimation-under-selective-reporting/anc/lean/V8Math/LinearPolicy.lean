import V8Math.AdaptivePosterior

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 200000
namespace V8.RealModel
noncomputable section

/-- A measurable row policy on all histories. The prefix condition makes
    arbitrary completions of the unobserved answer slots immaterial. -/
structure LinearPolicy (I : Type) (m : ℕ) (S : Type) [MeasurableSpace S] where
  rows : S × (Fin m → ℝ) → Fin m → I → ℝ
  measurable : Measurable rows
  prior : ∀ (s : S) (y z : Fin m → ℝ) (j : Fin m), (∀ k < j, y k = z k) → rows (s,y) j = rows (s,z) j

namespace LinearPolicy
variable {I S : Type} [MeasurableSpace S] [Fintype I] {m : ℕ}

def run (d : LinearPolicy I m S) : ℕ → S × (I → ℝ) → Fin m → ℝ
  | 0 => fun _ _ => 0
  | k+1 => fun u j => if j.val = k then rowRead (d.rows (u.1,run d k u) j) u.2 else run d k u j

def record (d : LinearPolicy I m S) (u : S × (I → ℝ)) := d.run m u
def realized (d : LinearPolicy I m S) (u : S × (I → ℝ)) := d.rows (u.1,d.record u)

theorem run_meas (d : LinearPolicy I m S) (k : ℕ) : Measurable (d.run k) := by
  induction k with
  | zero => rw [run]; exact measurable_const
  | succ k ih =>
    have hr := d.measurable.comp (measurable_fst.prodMk ih)
    rw [run]
    apply Measurable.of_eval
    intro j
    by_cases h : j.val=k
    · simp only [h,ite_true]
      unfold rowRead
      apply Finset.measurable_sum
      intro i _
      exact ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp hr)).mul
        ((measurable_pi_apply i).comp measurable_snd)
    · simp only [ite_eq_right h]
      exact (measurable_pi_apply j).comp ih

theorem record_meas (d : LinearPolicy I m S) : Measurable d.record := d.run_meas m

theorem realized_meas (d : LinearPolicy I m S) : Measurable d.realized :=
  d.measurable.comp (measurable_fst.prodMk d.record_meas)

theorem stable (d : LinearPolicy I m S) (u : S × (I → ℝ)) (j : Fin m)
    {l k : ℕ} (hj : j.val < l) (hl : l ≤ k) : d.run k u j = d.run l u j := by
  induction k,hl using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    simp only [run,ite_eq_right (by omega : j.val ≠ k),ih]

theorem record_eq (d : LinearPolicy I m S) (u : S × (I → ℝ)) (j : Fin m) :
    d.record u j = rowRead (d.realized u j) u.2 := by
  have hr := d.prior u.1 (d.run j.val u) (d.record u) j
    (fun k hk => (d.stable u k hk j.isLt.le).symm)
  unfold record realized
  rw [d.stable u j (Nat.lt_succ_self _) j.isLt]
  simp only [run,ite_true,hr,record]

theorem recordAnswers_eq (d : LinearPolicy I m S) (s : S) (x : I → ℝ) :
    recordAnswers (fun z => d.realized (s,z)) x = d.record (s,x) :=
  funext fun j => (d.record_eq _ j).symm

theorem adaptive (d : LinearPolicy I m S) (s : S) :
    AdaptiveRows (fun x => d.realized (s,x)) := by
  refine ⟨d.realized_meas.comp (measurable_const.prodMk measurable_id),?_⟩
  intro x y j h
  have hp (l : ℕ) (hl : l ≤ j.val) : ∀ k : Fin m, k.val < l →
      d.record (s,y) k = d.record (s,x) k := by
    induction l with
    | zero => intro k hk;omega
    | succ l ih =>
      intro k hk
      have he : d.realized (s,y) k = d.realized (s,x) k :=
        d.prior _ _ _ k (fun i hi => ih (by omega) i (by change i.val < k.val at hi;omega))
      rw [d.record_eq,d.record_eq (s,x),he]
      exact h k (show k.val < j.val by omega)
  exact d.prior _ _ _ _ (hp _ le_rfl)

end LinearPolicy

end
end V8.RealModel
