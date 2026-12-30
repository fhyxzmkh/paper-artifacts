import Paper.Feedback

set_option autoImplicit false

namespace Paper

variable {T : ℕ}

abbrev CountOffset (T : ℕ) := (t : Fin T) → (Fin t.val → ℤ) → ℤ

def integerPrefix (z : Fin T → ℤ) (t : Fin T) : Fin t.val → ℤ :=
  fun j => z ⟨j.val, j.isLt.trans t.isLt⟩

def removeOffsets (b : CountOffset T) (z : Fin T → ℤ) (t : Fin T) : ℤ :=
  z t - b t (integerPrefix z t)

def recoverOffsets (b : CountOffset T) (w : Fin T → ℤ) (t : Fin T) : ℤ :=
  w t + b t (fun j => recoverOffsets b w ⟨j.val, j.isLt.trans t.isLt⟩)
termination_by t.val
decreasing_by exact j.isLt

theorem recoverOffsets_step (b : CountOffset T) (w : Fin T → ℤ) (t : Fin T) :
    recoverOffsets b w t = w t + b t (integerPrefix (recoverOffsets b w) t) := by
  rw [recoverOffsets]
  rfl

theorem removeOffsets_recoverOffsets (b : CountOffset T) (w : Fin T → ℤ) :
    removeOffsets b (recoverOffsets b w) = w := by
  funext t
  rw [removeOffsets, recoverOffsets_step]
  omega

theorem recoverOffsets_removeOffsets (b : CountOffset T) (z : Fin T → ℤ) :
    recoverOffsets b (removeOffsets b z) = z := by
  have hh (j : ℕ) : ∀ t : Fin T, t.val = j → recoverOffsets b (removeOffsets b z) t = z t := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro t ht
      have hprefix : integerPrefix (recoverOffsets b (removeOffsets b z)) t = integerPrefix z t := by
        funext r
        exact ih r.val (ht ▸ r.isLt) ⟨r.val, r.isLt.trans t.isLt⟩ rfl
      rw [recoverOffsets_step, hprefix, removeOffsets]
      omega
  exact funext fun t => hh t.val t rfl

/-- A predictable offset can be removed from the whole path and recovered recursively. -/
def predictableOffsetEquiv (b : CountOffset T) : (Fin T → ℤ) ≃ (Fin T → ℤ) where
  toFun := removeOffsets b
  invFun := recoverOffsets b
  left_inv := recoverOffsets_removeOffsets b
  right_inv := removeOffsets_recoverOffsets b

end Paper