import Paper.SwapTaylor

set_option autoImplicit false

namespace Paper

open scoped BigOperators

variable {A : Type*} [Fintype A]

noncomputable def projectionMoment (p z : A → ℝ) (k : ℕ) : ℝ :=
  ∑ a, p a * (z a)^k

/-- The real cumulants, specified by the moment-cumulant recurrence. -/
noncomputable def realCumulant (m : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => m (n+1) -
      ∑ i ∈ Finset.range n, (n.choose (i+1) : ℝ) * m (i+1) * realCumulant m (n-i)
termination_by n => n
decreasing_by omega

noncomputable def projectionCumulant (p z : A → ℝ) (k : ℕ) : ℝ :=
  realCumulant (projectionMoment p z) k

theorem projectionCharacteristic_iteratedDeriv_zero (p z : A → ℝ) (k : ℕ) :
    iteratedDeriv k (projectionCharacteristic p z) 0 =
      Complex.I^k * (projectionMoment p z k : ℂ) := by
  rw [projectionCharacteristic_iteratedDeriv, complexExpectation, projectionMoment]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [zero_mul, phase, Complex.ofReal_zero, Complex.exp_zero, mul_one, mul_pow]
  ring

theorem projectionCumulant_eq_log_derivative (p z : A → ℝ) (hm : ∑ a, p a = 1) (k : ℕ) :
    iteratedDeriv k (fun x => Complex.log (projectionCharacteristic p z x)) 0 =
      Complex.I^k * (projectionCumulant p z k : ℂ) := by
  let f := projectionCharacteristic p z
  let g (x : ℝ) := Complex.log (f x)
  have h₀ : f 0 = 1 := projectionCharacteristic_at_zero p z hm
  have hslit : f 0 ∈ Complex.slitPlane := by rw [h₀]; exact Complex.one_mem_slitPlane
  change iteratedDeriv k g 0 = _
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp [iteratedDeriv_zero, projectionCumulant, realCumulant, g, h₀]
    | succ n =>
      have hrec := iteratedDeriv_log_leibniz (projectionCharacteristic_contDiff p z) hslit n
      change iteratedDeriv (n+1) f 0 = ∑ i ∈ Finset.range (n+1),
        (n.choose i : ℂ) * iteratedDeriv i f 0 * iteratedDeriv (n-i+1) g 0 at hrec
      rw [Finset.sum_range_succ', projectionCharacteristic_iteratedDeriv_zero] at hrec
      simp only [Nat.choose_zero_right, Nat.cast_one, iteratedDeriv_zero, h₀, mul_one, one_mul,
        Nat.sub_zero] at hrec
      have heq : ∑ i ∈ Finset.range n, (n.choose (i+1) : ℂ) *
          iteratedDeriv (i+1) f 0 * iteratedDeriv (n-(i+1)+1) g 0 =
          Complex.I^(n+1) * (∑ i ∈ Finset.range n, (n.choose (i+1) : ℂ) *
            (projectionMoment p z (i+1) : ℂ) * (projectionCumulant p z (n-i) : ℂ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [show n-(i+1)+1 = n-i by omega, ih (n-i) (by omega),
          projectionCharacteristic_iteratedDeriv_zero, ← show i+1+(n-i) = n+1 by omega, pow_add]
        ring
      rw [heq] at hrec
      have hh : iteratedDeriv (n+1) g 0 = Complex.I^(n+1)*(projectionMoment p z (n+1) : ℂ) -
          Complex.I^(n+1) * (∑ i ∈ Finset.range n, (n.choose (i+1) : ℂ) *
            (projectionMoment p z (i+1) : ℂ) * (projectionCumulant p z (n-i) : ℂ)) :=
        eq_sub_of_add_eq' hrec.symm
      rw [hh, ← mul_sub]
      congr 1
      unfold projectionCumulant
      rw [realCumulant]
      push_cast
      rfl

theorem projectionLogTaylorCoefficient_eq_cumulant (p z : A → ℝ) (hm : ∑ a, p a = 1) (k : ℕ) :
    logTaylorCoefficient (projectionCharacteristic p z) k 0 =
      Complex.I^k * (projectionCumulant p z k : ℂ) / (k.factorial : ℂ) := by
  rw [logTaylorCoefficient, projectionCumulant_eq_log_derivative p z hm]

end Paper

