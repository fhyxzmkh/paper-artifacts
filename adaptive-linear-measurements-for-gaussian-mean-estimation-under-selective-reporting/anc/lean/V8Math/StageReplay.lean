import V8Math.StageRule
import V8Math.BatchPath

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I] {n : ℕ}

theorem OrthoBlock.mix_answers {B : Fin n → I → ℝ} (h : OrthoBlock B)
    {a : Fin n → ℝ} {x : I → ℝ} (ha : ∀ i, B i ≠ 0 → a i = rowRead (B i) x) :
    SameAnswers B x (rowMix B a) := by
  classical
  intro i
  by_cases he : B i = 0
  · simp [he,rowRead]
  rw [rowRead_symm,rowRead_mix,rowRead,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [(h.row i).resolve_left he,mul_one,ha i he]
  · intro j _ hj
    rw [h.perp j i hj,mul_zero]

omit [Fintype I] in
theorem SlotPrefix.diff {A B : Fin n → I → ℝ} (h : SlotPrefix A B) (i : Fin n) :
    (B-A) i = 0 ∨ A i = 0 := by
  by_cases ha : A i = 0
  · exact Or.inr ha
  · exact Or.inl (by rw [Pi.sub_apply,h.keep ha,sub_self])

theorem SlotPrefix.perp {A B : Fin n → I → ℝ} (h : SlotPrefix A B)
    (ho : OrthoBlock B) : PerpBlocks A (B-A) := by
  intro i j
  by_cases ha : A i = 0
  · simp [ha,rowRead]
  rcases h.diff j with he|he
  · simp [he,rowRead]
  have hij : i ≠ j := fun e => ha (e.symm ▸ he)
  rw [← h.keep ha,Pi.sub_apply,he,sub_zero,ho.perp i j hij]

theorem SlotPrefix.block {A B : Fin n → I → ℝ} (h : SlotPrefix A B)
    (ho : OrthoBlock B) : OrthoBlock (B-A) := by
  constructor
  · intro i
    rcases h.diff i with he|he
    · exact Or.inl he
    · rw [Pi.sub_apply,he,sub_zero];exact ho.row i
  · intro i j hij
    rcases h.diff i with he|he
    · simp [he,rowRead]
    rcases h.diff j with hj|hj
    · simp [hj,rowRead]
    rw [Pi.sub_apply,Pi.sub_apply,he,hj,sub_zero,sub_zero,ho.perp i j hij]

namespace StageRule

def orth (d : StageRule I n) (j : ℕ) (x : I → ℝ) := gramSlots (d.path j x)
def history (d : StageRule I n) (j : ℕ) := recordAnswers (d.orth j)

theorem orth_causal (d : StageRule I n) (j : ℕ) : AdaptiveRows (d.orth j) := (d.causal j).gram

theorem orth_prefix (d : StageRule I n) (j : ℕ) (x : I → ℝ) :
    SlotPrefix (d.orth j x) (d.orth (j+1) x) := (d.retains j x).gram

def replay (d : StageRule I n) : ℕ → (Fin n → ℝ) → I → ℝ
  | 0 => fun _ => 0
  | j+1 => fun a => rowMix (d.orth (j+1) (d.replay j a)) a

theorem replay_meas (d : StageRule I n) (j : ℕ) : Measurable (d.replay j) := by
  induction j with
  | zero => rw [replay];exact measurable_const
  | succ j ih =>
    have hm := (d.orth_causal (j+1)).meas.comp ih
    rw [replay]
    apply Measurable.of_eval
    intro i
    unfold rowMix
    apply Finset.measurable_sum
    intro k _
    exact (measurable_pi_apply k).mul ((measurable_pi_apply i).comp ((measurable_pi_apply k).comp hm))

def Compatible (d : StageRule I n) (j : ℕ) (x : I → ℝ) (a : Fin n → ℝ) :=
  ∀ i, d.orth j x i ≠ 0 → a i = rowRead (d.orth j x i) x

theorem compatible (d : StageRule I n) (j : ℕ) (x : I → ℝ) :
    d.Compatible j x (d.history j x) := fun _ _ => rfl

theorem Compatible.old {d : StageRule I n} {j : ℕ} {x : I → ℝ} {a : Fin n → ℝ}
    (h : d.Compatible (j+1) x a) : d.Compatible j x a := by
  intro i hi
  have he := (d.orth_prefix j x).keep hi
  exact (h i (he.symm ▸ hi)).trans (by rw [he])

theorem replay_answers (d : StageRule I n) {j : ℕ} {x : I → ℝ} {a : Fin n → ℝ}
    (h : d.Compatible j x a) : SameAnswers (d.path j x) x (d.replay j a) := by
  induction j with
  | zero => intro i;simp [d.zero,rowRead]
  | succ j ih =>
    have he : d.orth (j+1) (d.replay j a) = d.orth (j+1) x :=
      congrArg gramSlots (d.prior j _ _ (ih h.old))
    rw [replay]
    dsimp only
    rw [he]
    exact (gramSlots_answers _ _ _).mp ((gramSlots_block _).mix_answers h)

theorem replay_rows (d : StageRule I n) {j : ℕ} {x : I → ℝ} {a : Fin n → ℝ}
    (h : d.Compatible j x a) : d.orth j (d.replay j a) = d.orth j x :=
  congrArg gramSlots ((d.causal _).agree (d.replay_answers h))

end StageRule

end
end V8.RealModel
