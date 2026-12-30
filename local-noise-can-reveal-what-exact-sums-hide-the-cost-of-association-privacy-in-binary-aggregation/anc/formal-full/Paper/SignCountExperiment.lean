import Paper.SignCountNormal
import Paper.RateTestingScalar
import Paper.ScoreIdentity

set_option autoImplicit false

namespace Paper

theorem countMass_eq_independentSignLatticeMass {n : ℕ} (g : ℝ)
    (x : Fin n → Bool) (k : Fin (n+1)) :
    ScalarRisk.countMass g x k =
      independentSignLatticeMass n (fun i => g*sign (x i)) (k.val : ℤ) := by
  unfold ScalarRisk.countMass independentSignLatticeMass
  apply Finset.sum_congr rfl
  intro y _
  have he : ScalarRisk.bitCount y = binaryCount y := rfl
  have hh : (((binaryCount y).val : ℤ) = (k.val : ℤ)) ↔ binaryCount y = k := by
    rw [Int.natCast_inj]
    exact Fin.val_inj
  by_cases h : ScalarRisk.bitCount y = k
  · rw [ite_eq_left h, ite_eq_left (hh.2 (he.symm.trans h))]
    unfold ScalarRisk.bitWeight
    apply Finset.prod_congr rfl
    intro i _
    cases hx : x i <;> cases y i <;> simp [hx,ScalarRisk.transition,signedBitWeight,sign,sub_eq_add_neg]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (he.trans (hh.1 h')))]

theorem signNormalizedCenter_fixed_input {n : ℕ} (g : ℝ) (x : Fin n → Bool) :
    signNormalizedCenter n (fun i => g*sign (x i)) = g*(∑ i, sign (x i))/Real.sqrt n := by
  unfold signNormalizedCenter
  rw [Finset.mul_sum]

theorem signNormalizedCenter_random_input {n : ℕ} (hn : 0 < n) (g θ : ℝ) :
    signNormalizedCenter n (fun _ => g*θ) = Real.sqrt n*g*θ := by
  unfold signNormalizedCenter
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hs := Real.sq_sqrt (Nat.cast_nonneg n)
  apply (div_eq_iff (show Real.sqrt (n : ℝ) ≠ 0 by positivity)).2
  calc
    (n : ℝ)*(g*θ) = (Real.sqrt n)^2*g*θ := by rw [hs]; ring
    _ = _ := by ring

theorem scoreObservedMass_eq_independentSignLatticeMass {n : ℕ} (g θ : ℝ) (k : Fin (n+1)) :
    Score.observedMass n g θ k = independentSignLatticeMass n (fun _ => g*θ) (k.val : ℤ) := by
  rw [Score.observedMass_eq_countMass, countMass_eq_independentSignLatticeMass]
  simp only [sign, ite_true, mul_one]

end Paper
