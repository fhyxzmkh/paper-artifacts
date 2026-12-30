import Paper.ApproxCurveArithmetic

open scoped BigOperators

set_option autoImplicit false

namespace Paper

/-- Nonnegative integer endpoints scaled by a common positive denominator. -/
structure ScaledInterval where
  lower : ℕ
  upper : ℕ

namespace ScaledInterval

def contains (D : ℕ) (r : ℝ) (a : ScaledInterval) : Prop :=
  (a.lower : ℝ) / D ≤ r ∧ r ≤ (a.upper : ℝ) / D

def ratio (D P L : ℕ) : ScaledInterval :=
  ⟨D * P / L, D * P / L + 1⟩

def mul (D : ℕ) (a b : ScaledInterval) : ScaledInterval :=
  ⟨a.lower * b.lower / D, a.upper * b.upper / D + 1⟩

private theorem nat_div_real_bounds {m d : ℕ} (hd : 0 < d) :
    ((m / d : ℕ) : ℝ) ≤ (m : ℝ) / d ∧ (m : ℝ) / d ≤ ((m / d : ℕ) + 1 : ℕ) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  constructor
  · apply (le_div_iff₀ hd').mpr
    exact_mod_cast Nat.div_mul_le_self m d
  · apply (div_le_iff₀ hd').mpr
    have h : m ≤ (m / d + 1) * d := by
      have hEq := Nat.mod_add_div m d
      have hm := Nat.mod_lt m hd
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (m / d) d]
      omega
    exact_mod_cast h

theorem ratio_contains {D P L : ℕ} (hD : 0 < D) (hL : 0 < L) :
    contains D ((P : ℝ) / L) (ratio D P L) := by
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have h := nat_div_real_bounds (m := D * P) hL
  unfold contains ratio
  push_cast at h ⊢
  constructor
  · exact (div_le_iff₀ hD').mpr (by convert h.1 using 1; ring)
  · exact (le_div_iff₀ hD').mpr (by convert h.2 using 1; ring)

theorem mul_contains {D : ℕ} (hD : 0 < D) {p q : ℝ} {a b : ScaledInterval}
    (ha : contains D p a) (hb : contains D q b) : contains D (p * q) (mul D a b) := by
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hp : 0 ≤ p := (div_nonneg (Nat.cast_nonneg _) hD'.le).trans ha.1
  have hq : 0 ≤ q := (div_nonneg (Nat.cast_nonneg _) hD'.le).trans hb.1
  have hlo := nat_div_real_bounds (m := a.lower * b.lower) hD
  have hup := nat_div_real_bounds (m := a.upper * b.upper) hD
  unfold contains mul
  push_cast at hlo hup ⊢
  constructor
  · calc
      _ ≤ ((a.lower : ℝ) * b.lower / D) / D :=
        div_le_div_of_nonneg_right hlo.1 hD'.le
      _ = ((a.lower : ℝ) / D) * ((b.lower : ℝ) / D) := by ring
      _ ≤ _ := mul_le_mul ha.1 hb.1 (by positivity) hp
  · calc
      _ ≤ ((a.upper : ℝ) / D) * ((b.upper : ℝ) / D) :=
        mul_le_mul ha.2 hb.2 hq (by positivity)
      _ = ((a.upper : ℝ) * b.upper / D) / D := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hup.2 hD'.le

def pow (D : ℕ) (a : ScaledInterval) (fuel n : ℕ) : ScaledInterval :=
  match fuel with
  | 0 => ⟨D, D⟩
  | f + 1 =>
    let b := pow D a f (n / 2)
    let c := mul D b b
    if n % 2 = 0 then c else mul D c a

theorem pow_contains {D : ℕ} (hD : 0 < D) {a : ScaledInterval} {p : ℝ}
    (ha : contains D p a) {fuel n : ℕ} (hn : n < 2 ^ fuel) :
    contains D (p ^ n) (pow D a fuel n) := by
  induction fuel generalizing n with
  | zero =>
    have n0 : n = 0 := by simpa using hn
    have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    simp [n0, pow, contains, hD']
  | succ f ih =>
    have hn' : n / 2 < 2 ^ f := by
      rw [pow_succ] at hn
      omega
    have hm := ih hn'
    have hsq := mul_contains hD hm hm
    by_cases h : n % 2 = 0
    · rw [pow, ite_eq_left h]
      have he : n / 2 + n / 2 = n := by omega
      simpa only [← pow_add, he] using hsq
    · rw [pow, ite_eq_right h]
      have he : n / 2 + n / 2 + 1 = n := by omega
      have hmul := mul_contains hD hsq ha
      rw [← pow_add, ← pow_succ, he] at hmul
      exact hmul

end ScaledInterval

/-- Fixed-point evaluation of the two report weights in one binomial layer.
The interval product is evaluated by repeated squaring. -/
def scaledPrivacyLayer (D T P Q L R S i : ℕ) : ℕ :=
  let p := ScaledInterval.ratio D P L
  let q := ScaledInterval.ratio D Q L
  let hp := ScaledInterval.mul D (ScaledInterval.pow D p 11 i) (ScaledInterval.pow D q 11 (T - i))
  let hq := ScaledInterval.mul D (ScaledInterval.pow D q 11 i) (ScaledInterval.pow D p 11 (T - i))
  (T.descFactorial i / i.factorial) * (S * hp.lower - R * hq.upper)

def scaledPrivacySubset (D T P Q L R S lo hi : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico lo hi, scaledPrivacyLayer D T P Q L R S i

theorem scaledPrivacyLayer_le {D T P Q R S L i : ℕ} {ε u : ℝ}
    (hp : truthProb u = (P : ℝ) / L) (hq : 1 - truthProb u = (Q : ℝ) / L)
    (hD : 0 < D) (hL : 0 < L) (hS : 0 < S) (hR : Real.exp ε ≤ (R : ℝ) / S)
    (hi : i ≤ T) (hT : T < 2^11) :
    (scaledPrivacyLayer D T P Q L R S i : ℝ) / ((S : ℝ) * D) ≤
      (T.choose i : ℝ) * max 0 (truthProb u ^ i * (1 - truthProb u) ^ (T - i) -
        Real.exp ε * ((1 - truthProb u) ^ i * truthProb u ^ (T - i))) := by
  let p := ScaledInterval.ratio D P L
  let q := ScaledInterval.ratio D Q L
  let A := ScaledInterval.mul D (ScaledInterval.pow D p 11 i) (ScaledInterval.pow D q 11 (T - i))
  let B := ScaledInterval.mul D (ScaledInterval.pow D q 11 i) (ScaledInterval.pow D p 11 (T - i))
  have hP : ScaledInterval.contains D ((P : ℝ) / L) p := ScaledInterval.ratio_contains hD hL
  have hQ : ScaledInterval.contains D ((Q : ℝ) / L) q := ScaledInterval.ratio_contains hD hL
  have hi' : i < 2^11 := hi.trans_lt hT
  have hT' : T - i < 2^11 := (Nat.sub_le T i).trans_lt hT
  have hA := (ScaledInterval.mul_contains hD (ScaledInterval.pow_contains hD hP hi')
    (ScaledInterval.pow_contains hD hQ hT')).1
  have hB := (ScaledInterval.mul_contains hD (ScaledInterval.pow_contains hD hQ hi')
    (ScaledInterval.pow_contains hD hP hT')).2
  change (A.lower : ℝ) / D ≤ ((P : ℝ) / L)^i * ((Q : ℝ) / L)^(T-i) at hA
  change ((Q : ℝ) / L)^i * ((P : ℝ) / L)^(T-i) ≤ (B.upper : ℝ) / D at hB
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  have hs : 0 < (S : ℝ) := by exact_mod_cast hS
  rw [hq, hp]
  change ((T.descFactorial i / i.factorial * (S * A.lower - R * B.upper) : ℕ) : ℝ) /
    ((S : ℝ) * D) ≤ _
  rw [← Nat.choose_eq_descFactorial_div_factorial]
  by_cases h : R * B.upper ≤ S * A.lower
  · push_cast [Nat.cast_sub h]
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine le_trans ?_ (le_max_right _ _)
    calc
      _ = (A.lower : ℝ) / D - ((R : ℝ) / S) * ((B.upper : ℝ) / D) := by
        field_simp [hd.ne', hs.ne']
      _ ≤ _ := by
        have hre : Real.exp ε * (((Q : ℝ) / L)^i * ((P : ℝ) / L)^(T-i)) ≤
            ((R : ℝ) / S) * ((B.upper : ℝ) / D) :=
          mul_le_mul hR hB (by positivity) (by positivity)
        linarith
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h), mul_zero, Nat.cast_zero, zero_div]
    exact mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)

theorem privacyCurve_gt_of_scaledCert {D T P Q R S L lo hi : ℕ} {ε u : ℝ}
    (hp : truthProb u = (P : ℝ) / L) (hq : 1 - truthProb u = (Q : ℝ) / L)
    (hD : 0 < D) (hL : 0 < L) (hS : 0 < S) (hR : Real.exp ε ≤ (R : ℝ) / S)
    (hhi : hi ≤ T+1) (hT : T < 2^11)
    (hcert : S * D < 10^10 * scaledPrivacySubset D T P Q L R S lo hi) :
    (1 / 10^10 : ℝ) < privacyCurve T ε u := by
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  have hs : 0 < (S : ℝ) := by exact_mod_cast hS
  have hSD : 0 < (S : ℝ) * D := mul_pos hs hd
  have hcert' : (S : ℝ) * D < (10^10 : ℝ) * (scaledPrivacySubset D T P Q L R S lo hi : ℝ) := by
    exact_mod_cast hcert
  calc
    _ < (scaledPrivacySubset D T P Q L R S lo hi : ℝ) / ((S : ℝ) * D) := by
      apply (div_lt_div_iff₀ (by positivity) hSD).mpr
      simpa [mul_comm (scaledPrivacySubset D T P Q L R S lo hi : ℝ)] using hcert'
    _ ≤ _ := by
      unfold scaledPrivacySubset privacyCurve
      push_cast
      rw [Finset.sum_div]
      let f (i : ℕ) := (T.choose i : ℝ) * max 0 (truthProb u^i * (1 - truthProb u)^(T-i) -
        Real.exp ε * ((1 - truthProb u)^i * truthProb u^(T-i)))
      have hsub : Finset.Ico lo hi ⊆ Finset.range (T+1) := by
        intro i hi'
        exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hi').2.trans_le hhi)
      calc
        _ ≤ ∑ i ∈ Finset.Ico lo hi, f i := by
          apply Finset.sum_le_sum
          intro i hi'
          exact scaledPrivacyLayer_le hp hq hD hL hS hR
            (Nat.le_of_lt_succ (Finset.mem_range.mp (hsub hi'))) hT
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
          mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)

end Paper
