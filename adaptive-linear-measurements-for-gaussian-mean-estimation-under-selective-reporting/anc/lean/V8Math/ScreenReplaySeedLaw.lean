import V8Math.ScreenReplayRead

open MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 450000

namespace V8.RealModel.ScreenReadPlan
noncomputable section

variable {N m : ℕ} (c : ScreenReadPlan N m) {S : Type} [MeasurableSpace S]

private theorem replay_seed_eq (s t : S) (y : BatchReplay.Answers m) (j : ℕ) :
    (c.program S).replay j (s,y) = (c.program S).replay j (t,y) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    calc
      (c.program S).replay (j+1) (s,y) =
          (c.program S).advance j s y ((c.program S).replay j (t,y)) :=
        congrArg ((c.program S).advance j s y) ih
      _ = _ := rfl

/-- The rows of the screen only depend on the report transcript. -/
theorem record_seed_eq (s t : S) (x : Reports N) : c.record (s,x) = c.record (t,x) := by
  let p := (c.program S).linearPolicy 2
  change p.run m (s,x) = p.run m (t,x)
  have hrun (j : ℕ) : p.run j (s,x) = p.run j (t,x) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      funext i
      simp only [LinearPolicy.run,ih]
      have h := congrArg (fun u : BatchReplay.State (Fin N) (SlotMask c.candidateCount) m => u.rows i)
        (c.replay_seed_eq s t (p.run j (t,x)) 2)
      change p.rows (s,p.run j (t,x)) i = p.rows (t,p.run j (t,x)) i at h
      rw [h]
  exact hrun m

end
end V8.RealModel.ScreenReadPlan
