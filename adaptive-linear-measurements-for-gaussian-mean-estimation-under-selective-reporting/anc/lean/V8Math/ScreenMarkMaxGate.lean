import V8Math.ScreenMarkJoint

open Set
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 250000

namespace V8.RealModel.ScreenGrid
noncomputable section

theorem markedMaximum_eq_eligible_gate {n : ℕ} {α c : ℝ}
    (hc : 0 ≤ c) (v : MarkSample n) :
    markedMaximum n α c v =
      if c < |v.1.1-v.1.2| ∧
          v.2 ∈ correctionAcceptance n α (max v.1.1 v.1.2-c)
      then max v.1.1 v.1.2 else 0 := by
  let a := v.1.1
  let b := v.1.2
  have swapMark_false {x y : ℝ} (h : x ≤ y) : ¬ y < x-c := by linarith only [h,hc]
  rcases le_total a b with h|h
  · have hN : ¬ markFirst n α c v := fun hM => swapMark_false h hM.1
    have hS : markFirst n α c (swapMark v) ↔
        c < b-a ∧ v.2 ∈ correctionAcceptance n α (b-c) := by
      change (a < b-c ∧ _) ↔ (c < b-a ∧ _)
      constructor
      · rintro ⟨h',hA⟩
        exact ⟨by linarith only [h'],hA⟩
      · rintro ⟨h',hA⟩
        exact ⟨by linarith only [h'],hA⟩
    rw [markedMaximum,ite_eq_right hN,max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h),neg_sub,hS]
    split_ifs <;> rfl
  · have hN : ¬ markFirst n α c (swapMark v) := fun hM => swapMark_false h hM.1
    have hS : markFirst n α c v ↔
        c < a-b ∧ v.2 ∈ correctionAcceptance n α (a-c) := by
      change (b < a-c ∧ _) ↔ (c < a-b ∧ _)
      constructor
      · rintro ⟨h',hA⟩
        exact ⟨by linarith only [h'],hA⟩
      · rintro ⟨h',hA⟩
        exact ⟨by linarith only [h'],hA⟩
    rw [markedMaximum,ite_eq_right hN,max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h),hS]
    split_ifs <;> rfl

theorem boundedMarkedMaximum_eq_eligible_gate {n : ℕ} {α c B : ℝ}
    (hc : 0 ≤ c) (hB : 0 ≤ B) (v : MarkSample n)
    (hMax : max v.1.1 v.1.2 ≤ B) :
    boundedMark B (markedMaximum n α c v) =
      if c < |v.1.1-v.1.2| ∧
          v.2 ∈ correctionAcceptance n α (max v.1.1 v.1.2-c)
      then max 0 (max v.1.1 v.1.2) else 0 := by
  rw [markedMaximum_eq_eligible_gate hc]
  split_ifs
  · rw [boundedMark,min_eq_right hMax]
  · rw [boundedMark,min_eq_right hB,max_self]

end
end V8.RealModel.ScreenGrid
