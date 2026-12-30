import Paper.ApproxCurveScaled

open scoped BigOperators

set_option autoImplicit false

namespace Paper

private def chooseStep (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => chooseStep n i * (n - i) / (i + 1)

private theorem chooseStep_eq (n i : ℕ) : chooseStep n i = n.choose i := by
  induction i with
  | zero => simp [chooseStep]
  | succ i ih =>
    rw [chooseStep, ih, ← Nat.choose_succ_right_eq]
    exact Nat.mul_div_cancel _ (Nat.succ_pos _)

private def fastScaledPrivacyLayer (D T P Q L R S i : ℕ) : ℕ :=
  let p := ScaledInterval.ratio D P L
  let q := ScaledInterval.ratio D Q L
  let hp := ScaledInterval.mul D (ScaledInterval.pow D p 11 i) (ScaledInterval.pow D q 11 (T - i))
  let hq := ScaledInterval.mul D (ScaledInterval.pow D q 11 i) (ScaledInterval.pow D p 11 (T - i))
  chooseStep T i * (S * hp.lower - R * hq.upper)

private theorem fastScaledPrivacyLayer_eq (D T P Q L R S i : ℕ) :
    fastScaledPrivacyLayer D T P Q L R S i = scaledPrivacyLayer D T P Q L R S i := by
  simp only [fastScaledPrivacyLayer, scaledPrivacyLayer, chooseStep_eq,
    Nat.choose_eq_descFactorial_div_factorial]

def fastScaledPrivacySubset (D T P Q L R S lo hi : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico lo hi, fastScaledPrivacyLayer D T P Q L R S i

theorem fastScaledPrivacySubset_eq (D T P Q L R S lo hi : ℕ) :
    fastScaledPrivacySubset D T P Q L R S lo hi = scaledPrivacySubset D T P Q L R S lo hi := by
  simp only [fastScaledPrivacySubset, scaledPrivacySubset, fastScaledPrivacyLayer_eq]

end Paper
