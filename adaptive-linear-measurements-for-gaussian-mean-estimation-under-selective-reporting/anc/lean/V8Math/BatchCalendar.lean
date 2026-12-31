import V8Math.PaperAdaptive

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {S I : Type} [MeasurableSpace S] [Fintype I] {n l : ℕ} {d : LinearPolicy I n S}

/-- Counts are cumulative through batch j. The design and end of batch j+1
    can be evaluated from any completion of the first count j answers.
    After early stopping, unused slots are zero. Empty batches are allowed. -/
structure BatchCalendar (d : LinearPolicy I n S) (batches : ℕ) where
  count : ℕ → S × (Fin n → ℝ) → ℕ
  meas : ∀ j, Measurable (count j)
  start : ∀ y, count 0 y = 0
  bounded : ∀ j y, count j y ≤ n
  grows : ∀ j y, count j y ≤ count (j+1) y
  before : ∀ (j : ℕ) (a : S) (y z : Fin n → ℝ), (∀ i : Fin n, i.val < count j (a,y) → z i = y i) →
    count (j+1) (a,z) = count (j+1) (a,y) ∧
    ∀ i : Fin n, i.val < count (j+1) (a,y) → d.rows (a,z) i = d.rows (a,y) i
  done : ∀ y (i : Fin n), count batches y ≤ i.val → d.rows y i = 0

namespace BatchCalendar

def used (c : BatchCalendar d l) (a : S) (j : ℕ) (x : I → ℝ) :=
  c.count j (a,d.record (a,x))

def soFar (c : BatchCalendar d l) (a : S) (j : ℕ) (x : I → ℝ) (i : Fin n) :=
  if i.val < c.used a j x then d.realized (a,x) i else 0

theorem soFar_meas (c : BatchCalendar d l) (a : S) (j : ℕ) : Measurable (c.soFar a j) := by
  have hm : Measurable (c.used a j) :=
    (c.meas j).comp (measurable_const.prodMk (d.fixedSeed_meas a))
  apply Measurable.of_eval
  intro i
  exact Measurable.ite (measurableSet_lt measurable_const hm)
    ((measurable_pi_apply i).comp (d.adaptive a).meas) measurable_const

theorem soFar_retains (c : BatchCalendar d l) (a : S) (j : ℕ) (x : I → ℝ) :
    SlotPrefix (c.soFar a j x) (c.soFar a (j+1) x) := by
  intro i hi k hk
  have he : i.val < c.used a j x := by
    by_contra h
    exact hi (ite_eq_right h)
  have h₁ : k.val < c.used a j x := lt_of_le_of_lt hk he
  have h₂ : k.val < c.used a (j+1) x := h₁.trans_le (c.grows _ _)
  rw [soFar,soFar,ite_eq_left h₁,ite_eq_left h₂]

theorem record_agree (c : BatchCalendar d l) (a : S) (j : ℕ) (x y : I → ℝ)
    (h : SameAnswers (c.soFar a j x) x y) :
    ∀ i : Fin n, i.val < c.used a j x → d.record (a,y) i = d.record (a,x) i := by
  intro i hi
  have h₁ : ∀ k < i, rowRead (d.realized (a,x) k) y = rowRead (d.realized (a,x) k) x := by
    intro k hk
    have hh := h k
    rw [soFar,ite_eq_left (lt_trans (show k.val < i.val from hk) hi)] at hh
    exact hh
  have he : d.realized (a,y) i = d.realized (a,x) i := (d.adaptive a).past x y i h₁
  rw [d.record_eq,d.record_eq (a,x),he]
  have hh := h i
  rw [soFar,ite_eq_left hi] at hh
  exact hh

theorem soFar_prior (c : BatchCalendar d l) (a : S) (j : ℕ) (x y : I → ℝ)
    (h : SameAnswers (c.soFar a j x) x y) :
    c.soFar a (j+1) y = c.soFar a (j+1) x := by
  obtain ⟨he,hr⟩ := c.before j a (d.record (a,x)) (d.record (a,y)) (c.record_agree a j x y h)
  funext i
  simp only [soFar,used,he,LinearPolicy.realized]
  by_cases hh : i.val < c.count (j+1) (a,d.record (a,x))
  · simp only [hh,ite_true,hr i hh]
  · simp only [hh,ite_false]

def stages (c : BatchCalendar d l) (a : S) : StageRule I n where
  path := c.soFar a
  meas := c.soFar_meas a
  zero x := by funext i;simp [soFar,used,c.start]
  retains := c.soFar_retains a
  prior := c.soFar_prior a

theorem terminal (c : BatchCalendar d l) (a : S) (x : I → ℝ) :
    (c.stages a).path l x = d.realized (a,x) := by
  funext i
  change c.soFar a l x i = _
  rw [soFar]
  split
  · rfl
  · rename_i h
    exact (c.done _ i (le_of_not_gt h)).symm

theorem inBatches (c : BatchCalendar d (l+1)) : d.InBatches l :=
  fun a => ⟨c.stages a,c.terminal a⟩

end BatchCalendar

end
end V8.RealModel
