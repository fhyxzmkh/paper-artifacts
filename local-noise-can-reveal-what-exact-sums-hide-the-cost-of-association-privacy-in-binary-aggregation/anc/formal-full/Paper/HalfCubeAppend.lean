import Paper.HalfCubePairsExperiment

set_option autoImplicit false

namespace Paper

variable {n T : ℕ}

/-- Append one input or output row to a finite population. -/
def appendOneRow (x : Matrix n T) (z : Row T) : Matrix (n + 1) T :=
  Fin.snoc x z

def appendOneRowEquiv (n T : ℕ) : Matrix n T × Row T ≃ Matrix (n + 1) T where
  toFun x := appendOneRow x.1 x.2
  invFun y := (Fin.init y, y (Fin.last n))
  left_inv x := by
    apply Prod.ext
    · funext i
      simp [appendOneRow, Fin.init]
    · simp [appendOneRow]
  right_inv y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [appendOneRow]
    · simp [appendOneRow, Fin.init]

theorem outputWeight_appendOneRow (Q : Channel T) (x y : Matrix n T) (r z : Row T) :
    outputWeight Q (appendOneRow x r) (appendOneRow y z) =
      outputWeight Q x y * Q.weight r z := by
  unfold outputWeight
  rw [Fin.prod_univ_castSucc]
  simp [appendOneRow]

theorem signSums_appendOneRow (x : Matrix n T) (r : Row T) (t : Fin T) :
    signSums (appendOneRow x r) t = signSums x t + (if r t then (1 : ℤ) else -1) := by
  unfold signSums
  rw [Fin.sum_univ_castSucc]
  simp [appendOneRow]

theorem counts_appendOneRow_eq {x y : Matrix n T} (h : counts x = counts y) (r : Row T) :
    counts (appendOneRow x r) = counts (appendOneRow y r) := by
  apply (signSums_eq_iff_counts_eq _ _).1
  have hS := (signSums_eq_iff_counts_eq _ _).2 h
  funext t
  rw [signSums_appendOneRow, signSums_appendOneRow, congrFun hS t]

theorem aggregateBlockSum_appendOneRow (V : Finset (Fin T)) (y : Matrix n T) (z : Row T) :
    aggregateBlockSum V (appendOneRow y z) = aggregateBlockSum V y + blockSignSum V z := by
  unfold aggregateBlockSum
  rw [Fin.sum_univ_castSucc]
  simp [appendOneRow]

theorem expect_appendOneRow (Q : Channel T) (x : Matrix n T) (r : Row T)
    (f : Counts (n + 1) T → ℝ) :
    expect Q (appendOneRow x r) f =
      ∑ xz : Matrix n T × Row T, (outputWeight Q x xz.1 * Q.weight r xz.2) *
        f (counts (appendOneRow xz.1 xz.2)) := by
  rw [expect_eq_sum_outputWeight]
  symm
  refine Fintype.sum_equiv (appendOneRowEquiv n T) _ _ fun xz => ?_
  exact congrArg (fun w => w * f (counts (appendOneRow xz.1 xz.2)))
    (outputWeight_appendOneRow Q x xz.1 r xz.2).symm

end Paper
