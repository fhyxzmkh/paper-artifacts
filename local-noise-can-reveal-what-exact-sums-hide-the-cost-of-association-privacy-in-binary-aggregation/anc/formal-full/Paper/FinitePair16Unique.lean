import Paper.FinitePair16Channel

set_option autoImplicit false

namespace Paper.FinitePair16

private noncomputable def quadratic (g : ℝ) : ℝ :=
  let Q := Real.exp 4 - 1
  (3369/8 * Q - 24576) * g^2 + (16384/3 - 1709/4*Q)*g + 1001/8*Q

private theorem quadratic_strictAnti : StrictAntiOn quadratic (Set.Ici (0 : ℝ)) := by
  let Q := Real.exp 4 - 1
  have hLo : (54.59815 : ℝ) ≤ Real.exp 4 :=
    (by norm_num : (54.59815 : ℝ) ≤ (2.71828182845904523534 : ℝ)^4).trans frontier_expFour_lower
  have hHi : Real.exp 4 ≤ (54.598151 : ℝ) :=
    frontier_expFour_upper.trans (by norm_num)
  have hA : 3369/8 * Q - 24576 < 0 := by unfold Q; linarith only [hHi]
  have hB : 16384/3 - 1709/4 * Q < 0 := by unfold Q; linarith only [hLo]
  intro x hx y _ hxy
  have h₁ := mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hx hxy.le 2) hA.le
  have h₂ := mul_lt_mul_of_neg_left hxy hB
  change (3369/8 * Q - 24576) * y^2 + (16384/3 - 1709/4*Q)*y + 1001/8*Q <
      (3369/8 * Q - 24576) * x^2 + (16384/3 - 1709/4*Q)*x + 1001/8*Q
  linarith only [h₁,h₂]

private theorem quadratic_zero {g x : ℝ}
    (h₁ : (x-1)*firstFree g = firstRest g (Real.exp 4))
    (h₂ : (x-1)*secondFree g = secondRest g (Real.exp 4)) : quadratic g = 0 := by
  calc
    _ = (secondFree g * firstRest g (Real.exp 4) -
        firstFree g * secondRest g (Real.exp 4)) / 4368 := by
      unfold quadratic firstFree secondFree firstRest secondRest
      ring
    _ = 0 := by rw [← h₁,← h₂]; ring

/-- The nonnegative gain satisfying the pair-moment equations of the original fractional
threshold is unique, so its enclosure selects the exact mathematical root. -/
theorem fractional_threshold_gain_unique {g g' x x' : ℝ} (hg : 0 ≤ g) (hg' : 0 ≤ g')
    (h₁ : (x-1)*firstFree g = firstRest g (Real.exp 4))
    (h₂ : (x-1)*secondFree g = secondRest g (Real.exp 4))
    (h₁' : (x'-1)*firstFree g' = firstRest g' (Real.exp 4))
    (h₂' : (x'-1)*secondFree g' = secondRest g' (Real.exp 4)) : g = g' :=
  quadratic_strictAnti.injOn hg hg' ((quadratic_zero h₁ h₂).trans (quadratic_zero h₁' h₂').symm)



/-- The gain used by the channel and its risk certificates equals every nonnegative
solution of the original fractional-threshold moment equations. -/
theorem pairGain16_eq_of_root {g x : ℝ} (hg : 0 ≤ g)
    (h₁ : (x-1)*firstFree g = firstRest g (Real.exp 4))
    (h₂ : (x-1)*secondFree g = secondRest g (Real.exp 4)) :
    Paper.pairGain16 = g := by
  have hP : 0 ≤ Paper.pairGain16 :=
    (by norm_num [gainLo] : (0 : ℝ) ≤ gainLo).trans Paper.pairGain16_bounds.1
  obtain ⟨y,_,hFirst,hSecond⟩ := Paper.pairGain16_root
  exact fractional_threshold_gain_unique hP hg hFirst hSecond h₁ h₂


end Paper.FinitePair16


