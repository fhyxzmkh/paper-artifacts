import V8Math.GramCausal
import V8Math.AffinePolicy

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I] {n : ℕ}

/-- Old nonzero slots and every earlier slot remain fixed. Zero slots at the end
    can be filled by the next batch. -/
def SlotPrefix (A B : Fin n → I → ℝ) :=
  ∀ i, A i ≠ 0 → ∀ k ≤ i, B k = A k

variable {A B C : Fin n → I → ℝ}

omit [Fintype I] in
theorem SlotPrefix.keep (h : SlotPrefix A B) {i : Fin n} (hi : A i ≠ 0) : B i = A i :=
  h i hi i le_rfl

omit [Fintype I] in
theorem SlotPrefix.trans (h : SlotPrefix A B) (k : SlotPrefix B C) : SlotPrefix A C := by
  intro i hi j hj
  have he : B i ≠ 0 := (h.keep hi).symm ▸ hi
  exact (k i he j hj).trans (h i hi j hj)

theorem SlotPrefix.answers (h : SlotPrefix A B) {x y : I → ℝ} (he : SameAnswers B x y) :
    SameAnswers A x y := by
  intro i
  by_cases hi : A i = 0
  · simp [hi,rowRead]
  · rw [← h.keep hi]
    exact he _

theorem SlotPrefix.gram (h : SlotPrefix A B) : SlotPrefix (gramSlots A) (gramSlots B) := by
  intro i hi j hj
  have ha : A i ≠ 0 := fun e => hi (gramSlots_zero A i e)
  exact gramSlots_prefix j fun k hk => h i ha k (hk.trans hj)

theorem SlotPrefix.advance {D E : (I → ℝ) → Fin n → I → ℝ}
    (hd : AdaptiveRows D) (me : Measurable E) (hp : ∀ x, SlotPrefix (D x) (E x))
    (hc : ∀ x y, SameAnswers (D x) x y → E y = E x) : AdaptiveRows E := by
  classical
  have hs (x y : I → ℝ) (i : Fin n) (h : ∀ k < i, rowRead (E x k) y = rowRead (E x k) x) :
      ∀ k < i, rowRead (D x k) y = rowRead (D x k) x := by
    intro k hk
    by_cases he : D x k = 0
    · simp [he,rowRead]
    · rw [← (hp x).keep he]
      exact h _ hk
  refine ⟨me,?_⟩
  intro x y i h
  have he := hs x y i h
  have heq (k : Fin n) (hk : k ≤ i) : D y k = D x k :=
    hd.past x y k fun j hj => he j (hj.trans_le hk)
  by_cases hx : ∃ k, i ≤ k ∧ D x k ≠ 0
  · obtain ⟨k,hk,hn⟩ := hx
    by_cases hy : ∃ j, i ≤ j ∧ D y j ≠ 0
    · obtain ⟨j,hj,hg⟩ := hy
      rw [hp y j hg i hj,heq i le_rfl,hp x k hn i hk]
    · have hall : SameAnswers (D y) y x := by
        intro j
        rcases lt_or_ge j i with hj|hj
        · rw [heq j hj.le]
          exact (he _ hj).symm
        · have hz : D y j = 0 := Classical.byContradiction fun hne => hy ⟨j,hj,hne⟩
          simp [hz,rowRead]
      exact congrFun (hc y x hall).symm _
  · apply congrFun (hc x y _)
    intro j
    rcases lt_or_ge j i with hj|hj
    · exact he _ hj
    · have hz : D x j = 0 := Classical.byContradiction fun hne => hx ⟨j,hj,hne⟩
      simp [hz,rowRead]

/-- A deterministic strategy evaluated on input x. Its cumulative row array
    after batch j+1 is constant on every answer fiber after batch j. -/
structure StageRule (I : Type) [Fintype I] (n : ℕ) where
  path : ℕ → (I → ℝ) → Fin n → I → ℝ
  meas : ∀ j, Measurable (path j)
  zero : ∀ x, path 0 x = 0
  retains : ∀ j x, SlotPrefix (path j x) (path (j+1) x)
  prior : ∀ j x y, SameAnswers (path j x) x y → path (j+1) y = path (j+1) x

namespace StageRule

theorem causal (d : StageRule I n) (j : ℕ) : AdaptiveRows (d.path j) := by
  induction j with
  | zero =>
    refine ⟨d.meas _,fun x y i _ => ?_⟩
    rw [d.zero,d.zero]
  | succ j ih => exact SlotPrefix.advance ih (d.meas _) (d.retains j) (d.prior j)

def shifted (d : StageRule I n) (v : I → ℝ) (s : ℝ) : StageRule I n where
  path j x := d.path j (v+s • x)
  meas j := ((d.causal j).affine v s).meas
  zero _ := d.zero _
  retains j _ := d.retains j _
  prior j x y h := d.prior j (v+s • x) (v+s • y) (fun k => affine_answer _ _ _ _ _ (h k))

end StageRule

end
end V8.RealModel
