import Paper.Cube

set_option autoImplicit false

namespace Paper

variable {T : ℕ}

private theorem flip_involutive (i : Fin T) : Function.Involutive (ExactHiding.flip i) := by
  intro x
  funext t
  by_cases ht : t = i
  · subst t; simp [ExactHiding.flip]
  · simp [ExactHiding.flip, ht]

theorem walshChar_flip_of_mem (I : Finset (Fin T)) (x : Row T) {i : Fin T} (hi : i ∈ I) :
    walshChar I (ExactHiding.flip i x) = -walshChar I x := by
  have htail : (∏ t ∈ I.erase i, sign (ExactHiding.flip i x t)) =
      ∏ t ∈ I.erase i, sign (x t) := by
    apply Finset.prod_congr rfl
    intro t ht
    simp [ExactHiding.flip, (Finset.mem_erase.mp ht).1]
  have hsign : sign (ExactHiding.flip i x i) = -sign (x i) := by
    simp only [ExactHiding.flip, ite_true]
    cases x i <;> norm_num [sign]
  simp only [walshChar]
  conv_lhs => rw [← Finset.mul_prod_erase I (fun t => sign (ExactHiding.flip i x t)) hi, hsign, htail]
  conv_rhs => rw [← Finset.mul_prod_erase I (fun t => sign (x t)) hi]
  ring

private theorem sum_walshChar_mul_zero_of_flipInvariant (I : Finset (Fin T)) (i : Fin T)
    (hi : i ∈ I) (f : Row T → ℝ) (hf : ∀ x, f (ExactHiding.flip i x) = f x) :
    ∑ x, walshChar I x * f x = 0 := by
  let e := (flip_involutive i).toPerm (ExactHiding.flip i)
  have h := Fintype.sum_equiv e (fun x => -(walshChar I x * f x))
    (fun x => walshChar I x * f x) (fun x => by
      change _ = walshChar I (ExactHiding.flip i x) * f (ExactHiding.flip i x)
      rw [walshChar_flip_of_mem I x hi, hf, neg_mul])
  rw [Finset.sum_neg_distrib] at h
  linarith

def replaceBit (i : Fin T) (x y : Row T) : Row T :=
  fun j => if j = i then y j else x j

noncomputable def swapDifference (f : Row T → ℝ) (i : Fin T) (x y : Row T) : ℝ :=
  f x + f y - f (replaceBit i x y) - f (replaceBit i y x)

theorem walshCoeff_eq_swapAverage (f : Row T → ℝ) (I : Finset (Fin T)) {i j : Fin T}
    (hi : i ∈ I) (hj : j ∈ I) (hne : j ≠ i) (y : Row T) :
    walshCoeff f I = uniformMean (fun x => walshChar I x * swapDifference f i x y) := by
  have hz₁ := sum_walshChar_mul_zero_of_flipInvariant I i hi (fun _ => f y) (fun _ => rfl)
  have hz₂ := sum_walshChar_mul_zero_of_flipInvariant I i hi (fun x => f (replaceBit i x y))
    (fun x => by
      apply congrArg f
      funext t
      by_cases ht : t = i <;> simp [replaceBit, ExactHiding.flip, ht])
  have hz₃ := sum_walshChar_mul_zero_of_flipInvariant I j hj (fun x => f (replaceBit i y x))
    (fun x => by
      apply congrArg f
      funext t
      by_cases ht : t = i
      · subst t; simp [replaceBit, ExactHiding.flip, Ne.symm hne]
      · simp [replaceBit, ht])
  unfold uniformMean walshCoeff rawWalsh swapDifference
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hz₁, hz₂, hz₃, add_zero, sub_zero, sub_zero]
  simp only [mul_comm (f _) (walshChar I _)]

theorem walshChar_abs (I : Finset (Fin T)) (x : Row T) : |walshChar I x| = 1 := by
  unfold walshChar
  rw [Finset.abs_prod]
  apply Finset.prod_eq_one
  intro t _
  cases x t <;> simp [sign]

theorem nonaffine_walshCoeff_bound_of_swaps (f : Row T → ℝ) (I : Finset (Fin T))
    (hI : 2 ≤ I.card) (e : ℝ) (hs : ∀ i x y, |swapDifference f i x y| ≤ e) :
    |walshCoeff f I| ≤ e := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  have hcard := Finset.card_erase_of_mem hi
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (I.erase i).card)
  obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
  let y : Row T := fun _ => false
  rw [walshCoeff_eq_swapAverage f I hi hj hne y]
  have hcardpos : (0 : ℝ) < Fintype.card (Row T) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Row T))
  unfold uniformMean
  rw [abs_div, abs_of_pos hcardpos]
  apply (div_le_iff₀ hcardpos).2
  calc
    _ ≤ ∑ x, |walshChar I x * swapDifference f i x y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Row T, e := by
      apply Finset.sum_le_sum
      intro x _
      simpa only [abs_mul, walshChar_abs, one_mul] using hs i x y
    _ = _ := by simp [mul_comm]

end Paper