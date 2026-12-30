import Paper.PredictableOffset

set_option autoImplicit false

namespace Paper

variable {T : ℕ}

abbrev FairGrid (m : Fin T → ℕ) := (t : Fin T) → Fin (m t) → Bool

structure FixedResidualRule (m : Fin T → ℕ) where
  offset : CountOffset T
  raw : (t : Fin T) → (Fin t.val → ℤ) → Fin (m t) → Bool

def orientFair (x u : Bool) : Bool := Bool.xor (Bool.xor x u) true

theorem orientFair_involutive (x : Bool) : Function.Involutive (orientFair x) := by
  intro u
  cases x <;> cases u <;> decide

variable {m : Fin T → ℕ}

def fairCountVector (u : FairGrid m) (t : Fin T) : ℤ := (binaryCount (u t)).val

def orientOnPath (a : FixedResidualRule m) (k : Fin T → ℤ) (u : FairGrid m) : FairGrid m :=
  fun t i => orientFair (a.raw t (integerPrefix k t) i) (u t i)

theorem orientOnPath_involutive (a : FixedResidualRule m) (k : Fin T → ℤ) :
    Function.Involutive (orientOnPath a k) :=
  fun u => funext fun t => funext fun i => orientFair_involutive (a.raw t (integerPrefix k t) i) (u t i)

def fairGridPath (a : FixedResidualRule m) (u : FairGrid m) (t : Fin T) : ℤ :=
  let p : Fin t.val → ℤ := fun j => fairGridPath a u ⟨j.val, j.isLt.trans t.isLt⟩
  (binaryCount (fun i => orientFair (a.raw t p i) (u t i))).val + a.offset t p
termination_by t.val
decreasing_by exact j.isLt

theorem fairGridPath_apply (a : FixedResidualRule m) (u : FairGrid m) (t : Fin T) :
    fairGridPath a u t =
      fairCountVector (orientOnPath a (fairGridPath a u) u) t +
        a.offset t (integerPrefix (fairGridPath a u) t) := by
  rw [fairGridPath]
  rfl

theorem fairGridPath_iff_onPath (a : FixedResidualRule m) (u : FairGrid m) (k : Fin T → ℤ) :
    fairGridPath a u = k ↔ removeOffsets a.offset k = fairCountVector (orientOnPath a k u) := by
  constructor
  · intro h
    funext t
    rw [← h, removeOffsets, fairGridPath_apply]
    omega
  · intro h
    have hh (j : ℕ) : ∀ t : Fin T, t.val = j → fairGridPath a u t = k t := by
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        intro t hval
        have he : integerPrefix (fairGridPath a u) t = integerPrefix k t := by
          funext i
          exact ih i.val (hval ▸ i.isLt) ⟨i.val, i.isLt.trans t.isLt⟩ rfl
        have hk := congrFun h t
        rw [removeOffsets] at hk
        have ho : orientOnPath a (fairGridPath a u) u t = orientOnPath a k u t := by
          funext i
          change orientFair (a.raw t (integerPrefix (fairGridPath a u) t) i) (u t i) =
            orientFair (a.raw t (integerPrefix k t) i) (u t i)
          rw [he]
        rw [fairGridPath_apply, he]
        change ((binaryCount (orientOnPath a (fairGridPath a u) u t)).val : ℤ) +
          a.offset t (integerPrefix k t) = k t
        rw [ho]
        exact (eq_sub_iff_add_eq.mp hk.symm)
    exact funext fun t => hh t.val t rfl

/-- An entire array of fair masks can be reoriented into reported fair bits by a bijection.
The inverse first recovers the path from the column counts and then inverts the signs. -/
def orientFairGridEquiv (a : FixedResidualRule m) : FairGrid m ≃ FairGrid m where
  toFun u := orientOnPath a (fairGridPath a u) u
  invFun v := orientOnPath a (recoverOffsets a.offset (fairCountVector v)) v
  left_inv u := by
    have he := (fairGridPath_iff_onPath a u (fairGridPath a u)).1 rfl
    change orientOnPath a
      (recoverOffsets a.offset (fairCountVector (orientOnPath a (fairGridPath a u) u)))
      (orientOnPath a (fairGridPath a u) u) = u
    rw [← he, recoverOffsets_removeOffsets, orientOnPath_involutive]
  right_inv v := by
    let k := recoverOffsets a.offset (fairCountVector v)
    have hk : fairGridPath a (orientOnPath a k v) = k := by
      apply (fairGridPath_iff_onPath a _ k).2
      rw [orientOnPath_involutive, removeOffsets_recoverOffsets]
    change orientOnPath a (fairGridPath a (orientOnPath a k v)) (orientOnPath a k v) = v
    rw [hk, orientOnPath_involutive]

theorem fairGridPath_recover (a : FixedResidualRule m) (u : FairGrid m) :
    fairGridPath a u = recoverOffsets a.offset (fairCountVector (orientFairGridEquiv a u)) := by
  have he := (fairGridPath_iff_onPath a u (fairGridPath a u)).1 rfl
  change _ = recoverOffsets a.offset (fairCountVector (orientOnPath a (fairGridPath a u) u))
  rw [← he, recoverOffsets_removeOffsets]

end Paper