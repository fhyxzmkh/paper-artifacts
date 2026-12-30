import Paper.ConditionalWalsh
import Paper.FairGrid

set_option autoImplicit false

namespace Paper

variable {T : ℕ} {m : Fin T → ℕ}

def fiberIntegers (k : (t : Fin T) → Fin (m t + 1)) (t : Fin T) : ℤ := (k t).val

def observedFairCounts (a : FixedResidualRule m) (u : FairGrid m) (t : Fin T) : Fin (m t + 1) :=
  binaryCount (orientFairGridEquiv a u t)

theorem fairGridPath_eq_of_observedFairCounts (a : FixedResidualRule m) (u : FairGrid m)
    (k : (t : Fin T) → Fin (m t + 1)) :
    observedFairCounts a u = k ↔ fairGridPath a u = recoverOffsets a.offset (fiberIntegers k) := by
  rw [fairGridPath_recover]
  constructor
  · intro h
    exact congrArg (recoverOffsets a.offset) (congrArg fiberIntegers h)
  · intro h
    have hw := congrArg (removeOffsets a.offset) h
    rw [removeOffsets_recoverOffsets, removeOffsets_recoverOffsets] at hw
    funext t
    apply Fin.ext
    have hv := congrFun hw t
    change ((observedFairCounts a u t).val : ℤ) = (k t).val at hv
    exact_mod_cast hv

def selectedMaskRow (a : FixedResidualRule m) (i : (t : Fin T) → Fin (m t))
    (w : FairGrid m) : Row T := fun t => (orientFairGridEquiv a).symm w t (i t)

def selectedRawSigns (a : FixedResidualRule m) (i : (t : Fin T) → Fin (m t))
    (k : (t : Fin T) → Fin (m t + 1)) (t : Fin T) : ℝ :=
  sign (a.raw t (integerPrefix (recoverOffsets a.offset (fiberIntegers k)) t) (i t))

theorem selectedMaskRow_sign_on_fiber (a : FixedResidualRule m) (i : (t : Fin T) → Fin (m t))
    (k : (t : Fin T) → Fin (m t + 1)) (w : FairGrid m)
    (hw : ∀ t, binaryCount (w t) = k t) (t : Fin T) :
    sign (selectedMaskRow a i w t) = selectedRawSigns a i k t * sign (w t (i t)) := by
  have hcount : fairCountVector w = fiberIntegers k := funext fun j =>
    congrArg (fun q : Fin (m j + 1) => (q.val : ℤ)) (hw j)
  change sign (orientFair (a.raw t (integerPrefix (recoverOffsets a.offset (fairCountVector w)) t)
    (i t)) (w t (i t))) = _
  rw [hcount]
  unfold selectedRawSigns
  cases a.raw t (integerPrefix (recoverOffsets a.offset (fiberIntegers k)) t) (i t) <;>
    cases w t (i t) <;> norm_num [sign, orientFair]

noncomputable def fairFiberAverage {K : Type*} [DecidableEq K]
    (obs : FairGrid m → K) (k : K) (f : FairGrid m → ℝ) : ℝ :=
  (∑ w, if obs w = k then f w else 0) / (∑ w : FairGrid m, if obs w = k then 1 else 0)

noncomputable def markedFiberAverage (a : FixedResidualRule m) (i : (t : Fin T) → Fin (m t))
    (k : (t : Fin T) → Fin (m t + 1)) (f : Row T → ℝ) : ℝ :=
  fairFiberAverage (fun w t => binaryCount (w t)) k (fun w => f (selectedMaskRow a i w))

theorem markedFiberAverage_walsh (a : FixedResidualRule m) (i : (t : Fin T) → Fin (m t))
    (k : (t : Fin T) → Fin (m t + 1)) (I : Finset (Fin T)) :
    markedFiberAverage a i k (walshChar I) =
      ∏ t ∈ I, selectedRawSigns a i k t * ((2 * ((k t).val : ℝ) - m t) / m t) := by
  classical
  have hf (w : FairGrid m) :
      (if (fun t => binaryCount (w t)) = k then walshChar I (selectedMaskRow a i w) else 0) =
        if (∀ t, binaryCount (w t) = k t) then
          ∏ t ∈ I, selectedRawSigns a i k t * sign (w t (i t)) else 0 := by
    simp only [funext_iff]
    by_cases hw : ∀ t, binaryCount (w t) = k t
    · rw [ite_eq_left hw, ite_eq_left hw]
      simp only [walshChar, selectedMaskRow_sign_on_fiber a i k w hw]
    · simp only [hw, ite_false]
  unfold markedFiberAverage fairFiberAverage
  calc
    _ = (∑ w : FairGrid m, if (∀ t, binaryCount (w t) = k t) then
          ∏ t ∈ I, selectedRawSigns a i k t * sign (w t (i t)) else 0) /
        (∑ w : FairGrid m, if (∀ t, binaryCount (w t) = k t) then 1 else 0) := by
      congr 1
      · exact Finset.sum_congr rfl (fun w _ => hf w)
      · apply Finset.sum_congr rfl
        intro w _
        simp only [funext_iff]
    _ = _ := conditionalWalsh_fairColumns m i k (selectedRawSigns a i k) I

theorem markedFiberAverage_fourier (a : FixedResidualRule m) (i : (t : Fin T) → Fin (m t))
    (k : (t : Fin T) → Fin (m t + 1)) (f : Row T → ℝ) :
    markedFiberAverage a i k f = ∑ I, walshCoeff f I *
      ∏ t ∈ I, selectedRawSigns a i k t * ((2 * ((k t).val : ℝ) - m t) / m t) := by
  classical
  simp only [← markedFiberAverage_walsh a i k]
  have hf (w : FairGrid m) :
      (if (fun t => binaryCount (w t)) = k then
        f (selectedMaskRow a i w) else 0) =
      ∑ I, walshCoeff f I * (if (fun t => binaryCount (w t)) = k then
        walshChar I (selectedMaskRow a i w) else 0) := by
    by_cases h : (fun t => binaryCount (w t)) = k
    · simp only [h, ite_true, walsh_inversion]
    · simp only [h, ite_false, mul_zero, Finset.sum_const_zero]
  simp only [markedFiberAverage, fairFiberAverage, hf, ← mul_div_assoc, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]

end Paper