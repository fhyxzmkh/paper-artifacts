import Paper.GoodCoordinate


set_option autoImplicit false

namespace Paper

variable {T : ℕ}

def flipAt (t : Fin T) (y : Row T) : Row T := Function.update y t (!(y t))

@[simp] theorem flipAt_at (t : Fin T) (y : Row T) : flipAt t y t = !(y t) := by simp [flipAt]

@[simp] theorem flipAt_off (t s : Fin T) (h : s ≠ t) (y : Row T) : flipAt t y s = y s := by
  simp [flipAt, Function.update_of_ne h]

theorem flipAt_involutive (t : Fin T) : Function.Involutive (flipAt t) := by
  intro y
  funext s
  by_cases h : s = t
  · subst s
    simp
  · simp [h]

def flipAtEquiv (t : Fin T) : Row T ≃ Row T := (flipAt_involutive t).toPerm (flipAt t)

theorem walshChar_flipAt (t : Fin T) (I : Finset (Fin T)) (y : Row T) :
    walshChar I (flipAt t y) = if t ∈ I then -walshChar I y else walshChar I y := by
  classical
  unfold walshChar
  by_cases h : t ∈ I
  · rw [ite_eq_left h, ← Finset.mul_prod_erase I _ h, ← Finset.mul_prod_erase I _ h]
    have he : (∏ j ∈ I.erase t, sign (flipAt t y j)) = ∏ j ∈ I.erase t, sign (y j) := by
      exact Finset.prod_congr rfl (fun j hj => by simp [(Finset.mem_erase.mp hj).1])
    rw [flipAt_at, he]
    cases y t <;> simp [sign]
  · rw [ite_eq_right h]
    exact Finset.prod_congr rfl fun j hj => by
      have hne : j ≠ t := fun he => h (he ▸ hj)
      rw [flipAt_off t j hne]

theorem walshCoeff_flipAt (t : Fin T) (I : Finset (Fin T)) (f : Row T → ℝ) :
    walshCoeff (fun y => f (flipAt t y)) I =
      if t ∈ I then -walshCoeff f I else walshCoeff f I := by
  classical
  have he : rawWalsh (fun y => f (flipAt t y)) I = ∑ y, f y * walshChar I (flipAt t y) := by
    unfold rawWalsh
    refine Fintype.sum_equiv (flipAtEquiv t) _ _ (fun y => ?_)
    change f (flipAt t y) * walshChar I y =
      f (flipAt t y) * walshChar I (flipAt t (flipAt t y))
    rw [flipAt_involutive t]
  unfold walshCoeff
  rw [he]
  simp only [walshChar_flipAt]
  by_cases h : t ∈ I
  · simp only [h, ite_true, mul_neg, Finset.sum_neg_distrib, neg_div, rawWalsh]
  · simp [h, rawWalsh]

noncomputable def fairBitMarginal (t : Fin T) (p : Row T → ℝ) (y : Row T) : ℝ :=
  (p y + p (flipAt t y)) / 2

theorem walshCoeff_fairBitMarginal (t : Fin T) (I : Finset (Fin T)) (p : Row T → ℝ) :
    walshCoeff (fairBitMarginal t p) I =
      if t ∈ I then 0 else walshCoeff p I := by
  have he :
      walshCoeff (fairBitMarginal t p) I =
        (walshCoeff p I + walshCoeff (fun y => p (flipAt t y)) I) / 2 := by
    unfold fairBitMarginal walshCoeff rawWalsh
    have h (y : Row T) : ((p y + p (flipAt t y)) / 2) * walshChar I y =
        (p y * walshChar I y + p (flipAt t y) * walshChar I y) / 2 := by ring
    have hs : (∑ y, ((p y + p (flipAt t y)) / 2) * walshChar I y) =
        (∑ y, (p y * walshChar I y + p (flipAt t y) * walshChar I y)) / 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun y _ => h y)
    rw [hs, Finset.sum_add_distrib]
    ring
  rw [he, walshCoeff_flipAt]
  by_cases h : t ∈ I <;> simp [h]

theorem walshChar_mul_sign (t : Fin T) (I : Finset (Fin T)) (y : Row T) :
    sign (y t) * walshChar I y = walshChar (if t ∈ I then I.erase t else insert t I) y := by
  classical
  by_cases h : t ∈ I
  · unfold walshChar
    rw [ite_eq_left h, ← Finset.mul_prod_erase I _ h, ← mul_assoc]
    cases y t <;> simp [sign]
  · simp [h, walshChar, Finset.prod_insert]

theorem walshCoeff_tilt_fairBitMarginal (t : Fin T) (I : Finset (Fin T)) (p : Row T → ℝ) (a : ℝ) :
    walshCoeff (fun y => (1 + a * sign (y t)) * fairBitMarginal t p y) I =
      if t ∈ I then a * walshCoeff p (I.erase t) else walshCoeff p I := by
  classical
  have he : walshCoeff (fun y => (1 + a * sign (y t)) * fairBitMarginal t p y) I =
      walshCoeff (fairBitMarginal t p) I +
        a * walshCoeff (fairBitMarginal t p) (if t ∈ I then I.erase t else insert t I) := by
    have hp (y : Row T) :
        ((1 + a * sign (y t)) * fairBitMarginal t p y) * walshChar I y =
          fairBitMarginal t p y * walshChar I y +
            a * (fairBitMarginal t p y * walshChar (if t ∈ I then I.erase t else insert t I) y) := by
      rw [← walshChar_mul_sign]
      ring
    simp only [walshCoeff, rawWalsh, hp, Finset.sum_add_distrib, ← Finset.mul_sum, add_div,
      mul_div_assoc]
  rw [he, walshCoeff_fairBitMarginal, walshCoeff_fairBitMarginal]
  by_cases h : t ∈ I <;> simp [h]

end Paper
