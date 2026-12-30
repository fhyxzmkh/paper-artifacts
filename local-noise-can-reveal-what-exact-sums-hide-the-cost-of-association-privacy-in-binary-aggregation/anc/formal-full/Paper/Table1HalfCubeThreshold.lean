import Paper.Table1ThresholdProbability

set_option autoImplicit false

namespace Paper

/-- At an odd dimension the positive half of the cube is exactly the
integer-threshold event at the first level above the midpoint. -/
theorem halfCubeMask_eq_integerThresholdMask {T : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) (hT : Odd T) :
    halfCubeMask hε hT =
      integerThresholdMask T (Real.exp ε) (Real.one_le_exp_iff.2 hε) (T/2+1) := by
  have hOdd : 2*(T/2)+1 = T := by
    obtain ⟨r,hr⟩ := hT
    omega
  have hCut : 2*((T/2+1 : ℕ) : ℝ)-(T : ℝ) = 1 := by
    have hCast : 2*((T/2 : ℕ) : ℝ)+1 = (T : ℝ) := by exact_mod_cast hOdd
    push_cast
    linarith only [hCast]
  have hSign (y : Row T) : 1 ≤ cubeSignSum y ↔ 0 < cubeSignSum y := by
    rw [cubeSignSum_eq_layerIndex]
    have hc : (T : ℝ)-2*(layerIndex y).val =
        (((T : ℤ)-2*((layerIndex y).val : ℤ)) : ℝ) := by push_cast; rfl
    rw [hc]
    norm_cast
  let q := halfCubeMask hε hT
  let p := integerThresholdMask T (Real.exp ε) (Real.one_le_exp_iff.2 hε) (T/2+1)
  let raw (y : Row T) := integerThresholdRaw T (Real.exp ε) (T/2+1) (cubeSignSum y)
  let scale : ℝ := (Fintype.card (Row T) : ℝ)*(Real.exp ε+1)/2
  have hCard : 0 < (Fintype.card (Row T) : ℝ) := by
    rw [cube_card,Nat.cast_pow,Nat.cast_ofNat]
    positivity
  have hExp : 0 < Real.exp ε+1 := by positivity
  have hScale₀ : 0 < scale := div_pos (mul_pos hCard hExp) (by norm_num)
  have hScale (y : Row T) : raw y = scale*q.weight y := by
    change (if 2*((T/2+1 : ℕ) : ℝ)-(T : ℝ) ≤ cubeSignSum y then Real.exp ε else 1) =
      scale*((1+halfCubeKappa ε*(if 0 < cubeSignSum y then 1 else -1))/
        (Fintype.card (Row T) : ℝ))
    simp only [hCut,hSign]
    unfold scale halfCubeKappa
    by_cases hy : 0 < cubeSignSum y
    · simp only [ite_eq_left hy]
      field_simp [hCard.ne',hExp.ne']
      ring
    · simp only [ite_eq_right hy]
      field_simp [hCard.ne',hExp.ne']
      ring
  have hSum : ∑ y : Row T, raw y = scale := by
    simp_rw [hScale]
    rw [← Finset.mul_sum,q.mass,mul_one]
  have hWeight : q.weight = p.weight := by
    funext y
    change q.weight y = raw y/(∑ z : Row T, raw z)
    rw [hSum,hScale]
    exact (mul_div_cancel_left₀ _ hScale₀.ne').symm
  change q = p
  revert hWeight
  generalize q = q₀
  generalize p = p₀
  cases q₀
  cases p₀
  intro h
  cases h
  rfl

end Paper
