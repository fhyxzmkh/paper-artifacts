import V8Math.StageReplay
import V8Math.MeasuredLimit

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I] {n : ℕ}

namespace StageRule

def previousRows (d : StageRule I n) (j : ℕ) (a : Fin n → ℝ) := d.orth j (d.replay j a)
def upcoming (d : StageRule I n) (j : ℕ) (a : Fin n → ℝ) := d.orth (j+1) (d.replay j a)
def newRows (d : StageRule I n) (j : ℕ) (a : Fin n → ℝ) := d.upcoming j a-d.previousRows j a
def recoverPast (d : StageRule I n) (j : ℕ) (a : Fin n → ℝ) := d.history j (d.replay j a)

theorem previous_eq (d : StageRule I n) (j : ℕ) (x : I → ℝ) :
    d.previousRows j (d.history j x) = d.orth j x :=
  d.replay_rows (d.compatible _ _)

theorem upcoming_eq (d : StageRule I n) (j : ℕ) (x : I → ℝ) :
    d.upcoming j (d.history j x) = d.orth (j+1) x :=
  congrArg gramSlots (d.prior j _ _ (d.replay_answers (d.compatible j x)))

theorem recoverPast_eq (d : StageRule I n) (j : ℕ) (x : I → ℝ) :
    d.recoverPast j (d.history (j+1) x) = d.history j x := by
  have h := (d.compatible (j+1) x).old
  have he := (gramSlots_answers _ _ _).mpr (d.replay_answers h)
  unfold recoverPast
  change observeRows (d.orth j (d.replay j (d.history (j+1) x))) _ = _
  rw [d.replay_rows h]
  exact funext he

theorem previous_meas (d : StageRule I n) (j : ℕ) : Measurable (d.previousRows j) :=
  (d.orth_causal j).meas.comp (d.replay_meas j)

theorem new_meas (d : StageRule I n) (j : ℕ) : Measurable (d.newRows j) :=
  ((d.orth_causal (j+1)).meas.comp (d.replay_meas j)).sub (d.previous_meas j)

theorem recoverPast_meas (d : StageRule I n) (j : ℕ) : Measurable (d.recoverPast j) :=
  (d.orth_causal j).record_meas.comp (d.replay_meas j)

theorem batchHistory (d : StageRule I n) (j : ℕ) :
    BatchHistory (d.previousRows j) (d.newRows j) (d.history j) := by
  have he : d.previousRows j ∘ d.history j = d.orth j := funext (d.previous_eq j)
  refine ⟨d.previous_meas j,d.new_meas j,he.symm ▸ d.orth_causal j,?_,fun _ => gramSlots_block _,
    fun a => (d.orth_prefix j (d.replay j a)).block (gramSlots_block _),
    fun a => (d.orth_prefix j (d.replay j a)).perp (gramSlots_block _)⟩
  rw [he]
  rfl

def toPath (d : StageRule I n) : BatchPath I n where
  rows := d.previousRows
  fresh := d.newRows
  hist := d.history
  prev := d.recoverPast
  before := d.batchHistory
  prev_meas := d.recoverPast_meas
  recover := d.recoverPast_eq
  empty x := by
    rw [d.previous_eq]
    funext k
    exact gramSlots_zero _ _ (by rw [d.zero];rfl)
  step j x k := by
    rw [d.previous_eq,newRows,d.upcoming_eq,d.previous_eq,Pi.sub_apply]
    abel
  slot j x k := by
    rcases (d.orth_prefix j (d.replay j (d.history j x))).diff k with h|h
    · exact Or.inr h
    · exact Or.inl h

theorem toPath_projection (d : StageRule I n) (j : ℕ) (x y : I → ℝ) :
    pathProjection (d.toPath.rows j (d.toPath.hist j x)) y =
    pathProjection (d.path j x) y := by
  change pathProjection (d.previousRows j (d.history j x)) y = _
  rw [d.previous_eq,orth,pathProjection,gramSlots_residual,pathProjection]

theorem weighted_energy (d : StageRule I n) {v : NNReal} {f : ℝ → ℝ} {l : ℕ} {r s : ℝ}
    (hrs : r^2+s^2=1) (hr : r^2 < 1) (hl : 0 < l) (hv : 1/2 ≤ (v:ℝ))
    (mf : Measurable f) (hf : MemLp f 2 standardG)
    (hz : (∫ x, f x ∂standardG) = 0) (hi : Integrable (rangePenalty v l f) standardG) :
    (∫ z, vectorEnergy (pathProjection (d.path (l+1) z.1) (f ∘ latentAll r s z))
      ∂PairReference I) ≤ 1229000*(∫ u, rangePenalty v l f u ∂standardG)*n := by
  have h := d.toPath.weighted_energy hrs hr hl hv mf hf hz hi
  simp only [BatchPath.measured,d.toPath_projection] at h
  exact h

end StageRule

end
end V8.RealModel
