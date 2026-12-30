import Paper.Testing
import Paper.FairConditioning

set_option autoImplicit false

namespace Paper

open ScalarRisk

variable {m : ℕ}

noncomputable def fairSampleWeight (m : ℕ) : ℝ := (1 / 2 : ℝ) ^ m

noncomputable def fairCountMass (m : ℕ) (k : Fin (m + 1)) : ℝ :=
  countMass 0 (fun _ => true) k

noncomputable def fairCountMean (m : ℕ) (k : Fin (m + 1)) : ℝ :=
  (2 * (k.val : ℝ) - m) / m

theorem fairSampleWeight_eq_bitWeight_zero (x y : Bits m) : fairSampleWeight m = bitWeight 0 x y := by
  have h (a b : Bool) : transition 0 a b = 1 / 2 := by simp [transition]
  simp [fairSampleWeight, bitWeight, h]

theorem fairCountMass_eq_sum (k : Fin (m + 1)) :
    fairCountMass m k = ∑ w : Bits m, if binaryCount w = k then fairSampleWeight m else 0 := by
  unfold fairCountMass countMass
  apply Finset.sum_congr rfl
  intro w _
  change (if binaryCount w = k then bitWeight 0 (fun _ => true) w else 0) = _
  rw [← fairSampleWeight_eq_bitWeight_zero (fun _ : Fin m => true) w]

theorem fairCountMass_nonneg (k : Fin (m + 1)) : 0 ≤ fairCountMass m k :=
  countMass_nonneg (by norm_num) _ _

@[simp] theorem fairCountMass_sum (m : ℕ) : ∑ k, fairCountMass m k = 1 :=
  countMass_sum _ _

theorem fairCountMean_first (hm : 0 < m) :
    ∑ k, fairCountMass m k * fairCountMean m k = 0 := by
  let x : Bits m := fun _ => true
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have h := (count_centered_moments 0 x).1
  simp only [sub_zero, zero_mul, add_zero] at h
  unfold fairCountMass
  rw [sum_countMass_mul]
  have he (y : Bits m) : fairCountMean m (bitCount y) =
      (2 / (m : ℝ)) * ((bitCount y).val - (m : ℝ) * (1 / 2)) := by
    unfold fairCountMean
    field_simp
  simp only [he]
  have hp (y : Bits m) : bitWeight 0 x y * ((2 / (m : ℝ)) * ((bitCount y).val - m * (1 / 2))) =
      (2 / (m : ℝ)) * (bitWeight 0 x y * ((bitCount y).val - m * (1 / 2))) := by ring
  change ∑ y, bitWeight 0 x y * _ = _
  simp only [hp, ← Finset.mul_sum, h, mul_zero]

theorem fairCountMean_second (hm : 0 < m) :
    ∑ k, fairCountMass m k * (fairCountMean m k) ^ 2 = 1 / (m : ℝ) := by
  unfold fairCountMass
  rw [sum_countMass_mul]
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have he (y : Bits m) : empiricalSignMean y = fairCountMean m (bitCount y) := by
    unfold empiricalSignMean fairCountMean
    rw [sub_div, div_self hmR]
  simpa only [he, signSampleMass, zero_pow (by decide : 2 ≠ 0),
    sub_zero] using empiricalSignMean_meanSquared hm 0

end Paper