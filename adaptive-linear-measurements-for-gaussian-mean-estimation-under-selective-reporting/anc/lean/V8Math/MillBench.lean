import V8Math.MillSound

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open MillCheck

theorem mill_fixed_204 :
    1.00041927 < fixedMinimax 1000000 204 0.012/millUnit^2 := by
  have hr : MillRange 1000000 204 (millWidth 100) :=
    mill_range le_rfl (by norm_num) le_rfl
  have hf := (cert_sound hr le_rfl (by norm_num) one_million_check).trans (mill_lower hr)
  push_cast at hf
  exact hf

theorem mill_fixed_three :
    1.002075708 < fixedMinimax 5000000 3 0.012/millUnit^2 := by
  have hr : MillRange 5000000 3 (millWidth 1) :=
    mill_range (by norm_num) (by norm_num) (by norm_num)
  have hf := (cert_sound hr (by norm_num) (by norm_num) five_million_check).trans (mill_lower hr)
  push_cast at hf
  exact hf

theorem mill_ceiling_201 : millCeiling 1000000 100 < 1.00038221 := by
  apply (upper_bound le_rfl le_rfl).trans_lt
  have hh := (Rat.cast_lt (K := ℝ)).mpr one_ceiling_check
  push_cast at hh
  exact hh

theorem mill_ceiling_three : millCeiling 5000000 1 < 1.00207526 := by
  apply (upper_bound (by norm_num) (by norm_num)).trans_lt
  have hh := (Rat.cast_lt (K := ℝ)).mpr five_ceiling_check
  push_cast at hh
  exact hh

theorem mill_gap_extra :
    millCeiling 1000000 100+0.000037 < millFloor 1000000 204 (millWidth 100) := by
  have hr : MillRange 1000000 204 (millWidth 100) :=
    mill_range le_rfl (by norm_num) le_rfl
  have h := gap_sound (L := 0.000037) hr le_rfl (by norm_num) one_gap_check
  push_cast at h
  exact h

theorem mill_gap_large {k : ℕ} (h₁ : 50 ≤ k) (h₂ : k ≤ 100) :
    millCeiling 1000000 k+0.000019 < millFloor 1000000 (2*k+2) (millWidth k) := by
  have ha := List.all_eq_true.mp large_check (k-50) (List.mem_range.mpr (by omega))
  rw [largeCase,Nat.sub_add_cancel h₁] at ha
  have hr : MillRange 1000000 (2*k+2) (millWidth k) := mill_range le_rfl (by omega) h₂
  have h := gap_sound (L := 0.000019) hr h₂ (by omega) ha
  push_cast at h
  exact h

theorem mill_gap_small {k : ℕ} (h₁ : 1 ≤ k) (h₂ : k ≤ 100) :
    millCeiling 5000000 k+0.00000045 < millFloor 5000000 (2*k+1) (millWidth k) := by
  have ha := List.all_eq_true.mp small_check (k-1) (List.mem_range.mpr (by omega))
  rw [smallCase,Nat.sub_add_cancel h₁] at ha
  have hr : MillRange 5000000 (2*k+1) (millWidth k) := mill_range (by norm_num) (by omega) h₂
  have h := gap_sound (L := 0.00000045) hr h₂ (by omega) ha
  push_cast at h
  exact h

end
end V8.RealModel
