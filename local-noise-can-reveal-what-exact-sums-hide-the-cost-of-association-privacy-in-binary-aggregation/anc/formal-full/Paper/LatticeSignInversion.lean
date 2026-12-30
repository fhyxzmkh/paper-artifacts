import Paper.LatticeCharacteristic
import Paper.LatticeCenterLimit
import Paper.LatticeScaledInversion
import Paper.Feedback

set_option autoImplicit false

namespace Paper

noncomputable def signLatticeSpacing (n : ℕ) : ℝ := 2 / Real.sqrt n

noncomputable def signLatticeOrigin (n : ℕ) (m : Fin n → ℝ) : ℝ :=
  (-(n : ℝ) - ∑ i, m i) / Real.sqrt n

private theorem signSum_eq_binaryCount {n : ℕ} (y : Fin n → Bool) :
    ∑ i, sign (y i) = 2 * ((binaryCount y).val : ℝ) - n := by
  let x : Matrix n 1 := fun i _ => y i
  have he := congrArg (fun z : ℤ => (z : ℝ)) (signSums_eq_countPos x 0)
  simp only [signSums, x] at he
  push_cast at he
  change (∑ i, ((if y i = true then (1 : ℤ) else -1) : ℝ)) =
    2 * ((binaryCount y).val : ℝ) - n at he
  have hterm (i : Fin n) :
      (if y i = true then (1 : ℝ) else -1) = sign (y i) := by
    cases y i <;> norm_num [sign]
  simpa only [Int.cast_ite, Int.cast_one, Int.cast_neg, hterm] using he

noncomputable def independentSignLatticeMass (n : ℕ) (m : Fin n → ℝ) (k : ℤ) : ℝ :=
  ∑ y : Fin n → Bool, if ((binaryCount y).val : ℤ) = k then
    ∏ i, signedBitWeight (m i) (y i) else 0

theorem signLatticeSpacing_pos {n : ℕ} (hn : 0 < n) : 0 < signLatticeSpacing n := by
  unfold signLatticeSpacing
  positivity

theorem finiteLatticeCharacteristic_independentSign (n : ℕ) (m : Fin n → ℝ) (s : ℝ) :
    finiteLatticeCharacteristic (fun y : Fin n → Bool => ∏ i, signedBitWeight (m i) (y i))
      (fun y => ((binaryCount y).val : ℤ)) (signLatticeOrigin n m) (signLatticeSpacing n) s =
      centeredIndependentSignPhi n m s := by
  unfold finiteLatticeCharacteristic centeredIndependentSignPhi
  rw [← independentSign_characteristic, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [signSum_eq_binaryCount]
  unfold signLatticeOrigin signLatticeSpacing
  push_cast
  ring

theorem independentSignLattice_inversion {n : ℕ} (hn : 0 < n) (m : Fin n → ℝ) (k : ℤ) :
    (∫ s : ℝ in -(Real.pi/signLatticeSpacing n)..Real.pi/signLatticeSpacing n,
      centeredIndependentSignPhi n m s *
        Complex.exp (-(((signLatticeOrigin n m + signLatticeSpacing n*(k : ℝ))*s : ℝ) : ℂ)*
          Complex.I)) =
      (2*(Real.pi : ℂ)) * ((independentSignLatticeMass n m k / signLatticeSpacing n : ℝ) : ℂ) := by
  have h := finiteLattice_inversion_scaled (fun y : Fin n → Bool => ∏ i, signedBitWeight (m i) (y i))
    (fun y => ((binaryCount y).val : ℤ)) (signLatticeOrigin n m) (signLatticeSpacing n)
    (signLatticeSpacing_pos hn) k
  simp only [finiteLatticeCharacteristic_independentSign] at h
  simp_rw [show ∀ s : ℝ, (signLatticeOrigin n m + signLatticeSpacing n*(k : ℝ))*s =
    s*(signLatticeOrigin n m + signLatticeSpacing n*(k : ℝ)) from fun _ => mul_comm _ _]
  have hm : (independentSignLatticeMass n m k : ℂ) =
      ∑ y : Fin n → Bool, if ((binaryCount y).val : ℤ) = k then
        ((∏ i, signedBitWeight (m i) (y i) : ℝ) : ℂ) else 0 := by
    unfold independentSignLatticeMass
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro y _
    split <;> simp_all
  rw [h, Complex.ofReal_div, hm]
  ring

end Paper
