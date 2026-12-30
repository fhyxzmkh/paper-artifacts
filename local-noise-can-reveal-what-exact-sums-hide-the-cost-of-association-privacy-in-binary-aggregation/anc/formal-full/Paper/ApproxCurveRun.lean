import Paper.ApproxCurveScaled

open scoped BigOperators

set_option autoImplicit false

namespace Paper

/-- A consecutive block of hockey-stick terms. The two report weights and
the binomial coefficient are propagated to the next layer. -/
def scaledPrivacyRun (D T P Q R S : ℕ) :
    (len i coefficient : ℕ) → ScaledInterval → ScaledInterval → ℕ
  | 0, _, _, _, _ => 0
  | len + 1, i, coefficient, A, B =>
      coefficient * (S * A.lower - R * B.upper) +
        scaledPrivacyRun D T P Q R S len (i + 1)
          (coefficient * (T - i) / (i + 1))
          (ScaledInterval.mul D A (ScaledInterval.ratio D P Q))
          (ScaledInterval.mul D B (ScaledInterval.ratio D Q P))

private theorem shiftWeight {P Q L T i : ℕ} (hL : 0 < L) (hQ : 0 < Q) (hi : i < T) :
    (((P : ℝ) / L)^i * ((Q : ℝ) / L)^(T-i)) * ((P : ℝ) / Q) =
      ((P : ℝ) / L)^(i+1) * ((Q : ℝ) / L)^(T-(i+1)) := by
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hId : T - i = T - (i + 1) + 1 := by omega
  rw [hId, pow_succ ((Q : ℝ) / L), pow_succ ((P : ℝ) / L)]
  field_simp [hL', hQ']

private theorem scaledLayer_le_of_contains {D T P Q R S L i : ℕ} {ε u : ℝ}
    {A B : ScaledInterval}
    (hp : truthProb u = (P : ℝ) / L) (hq : 1 - truthProb u = (Q : ℝ) / L)
    (hD : 0 < D) (hS : 0 < S) (hR : Real.exp ε ≤ (R : ℝ) / S)
    (hA : A.contains D (((P : ℝ) / L)^i * ((Q : ℝ) / L)^(T-i)))
    (hB : B.contains D (((Q : ℝ) / L)^i * ((P : ℝ) / L)^(T-i))) :
    ((T.choose i * (S * A.lower - R * B.upper) : ℕ) : ℝ) / ((S : ℝ) * D) ≤
      (T.choose i : ℝ) * max 0 (truthProb u ^ i * (1 - truthProb u) ^ (T - i) -
        Real.exp ε * ((1 - truthProb u) ^ i * truthProb u ^ (T - i))) := by
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  have hs : 0 < (S : ℝ) := by exact_mod_cast hS
  rw [hq, hp]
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
          mul_le_mul hR hB.2 (by positivity) (by positivity)
        linarith [hA.1]
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h), mul_zero, Nat.cast_zero, zero_div]
    exact mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)

private noncomputable def curveLayer (T : ℕ) (ε u : ℝ) (i : ℕ) : ℝ :=
  (T.choose i : ℝ) * max 0 (truthProb u ^ i * (1 - truthProb u) ^ (T - i) -
    Real.exp ε * ((1 - truthProb u) ^ i * truthProb u ^ (T - i)))

private theorem scaledPrivacyRun_le {D T P Q R S L len i : ℕ} {ε u : ℝ}
    {A B : ScaledInterval}
    (hp : truthProb u = (P : ℝ) / L) (hq : 1 - truthProb u = (Q : ℝ) / L)
    (hD : 0 < D) (hP : 0 < P) (hQ : 0 < Q) (hL : 0 < L) (hS : 0 < S)
    (hR : Real.exp ε ≤ (R : ℝ) / S) (hi : i + len ≤ T + 1)
    (hA : A.contains D (((P : ℝ) / L)^i * ((Q : ℝ) / L)^(T-i)))
    (hB : B.contains D (((Q : ℝ) / L)^i * ((P : ℝ) / L)^(T-i))) :
    (scaledPrivacyRun D T P Q R S len i (T.choose i) A B : ℝ) / ((S : ℝ) * D) ≤
      ∑ j ∈ Finset.range len, curveLayer T ε u (i+j) := by
  induction len generalizing i A B with
  | zero => simp [scaledPrivacyRun]
  | succ len ih =>
    have hfirst := scaledLayer_le_of_contains hp hq hD hS hR hA hB
    have hCoeff : T.choose i * (T-i) / (i+1) = T.choose (i+1) := by
      rw [← Nat.choose_succ_right_eq]
      exact Nat.mul_div_cancel _ (Nat.succ_pos _)
    rw [scaledPrivacyRun, hCoeff]
    push_cast
    rw [add_div, Finset.sum_range_succ']
    simp only [Nat.add_zero, ← Nat.add_assoc]
    by_cases lenZero : len = 0
    · subst len
      simpa [curveLayer, scaledPrivacyRun] using hfirst
    · have hlt : i < T := by omega
      have hNextA := ScaledInterval.mul_contains hD hA
        (ScaledInterval.ratio_contains (P := P) hD hQ)
      have hNextB := ScaledInterval.mul_contains hD hB
        (ScaledInterval.ratio_contains (P := Q) hD hP)
      rw [shiftWeight hL hQ hlt] at hNextA
      rw [shiftWeight hL hP hlt] at hNextB
      have hRest := ih (i := i+1) (by omega) hNextA hNextB
      have hSum := (add_le_add hfirst hRest).trans_eq (add_comm _ _)
      push_cast at hSum
      simpa only [Nat.add_assoc, Nat.one_add, Nat.succ_eq_add_one, curveLayer] using hSum

/-- A short interval run evaluates only the two initial report weights by
squaring and advances all remaining report weights by rational ratios. -/
def scaledPrivacyRunNumer (D T P Q L R S lo hi : ℕ) : ℕ :=
  let p := ScaledInterval.ratio D P L
  let q := ScaledInterval.ratio D Q L
  let A := ScaledInterval.mul D (ScaledInterval.pow D p 11 lo) (ScaledInterval.pow D q 11 (T-lo))
  let B := ScaledInterval.mul D (ScaledInterval.pow D q 11 lo) (ScaledInterval.pow D p 11 (T-lo))
  scaledPrivacyRun D T P Q R S (hi-lo) lo (T.descFactorial lo / lo.factorial) A B

theorem privacyCurve_gt_of_runCert {D T P Q R S L lo hi : ℕ} {ε u : ℝ}
    (hp : truthProb u = (P : ℝ) / L) (hq : 1 - truthProb u = (Q : ℝ) / L)
    (hD : 0 < D) (hP : 0 < P) (hQ : 0 < Q) (hL : 0 < L) (hS : 0 < S)
    (hR : Real.exp ε ≤ (R : ℝ) / S) (hlo : lo ≤ hi) (hhi : hi ≤ T + 1)
    (hT : T < 2^11) (hlo' : lo < 2^11)
    (hcert : S * D < 10^10 * scaledPrivacyRunNumer D T P Q L R S lo hi) :
    (1 / 10^10 : ℝ) < privacyCurve T ε u := by
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  have hs : 0 < (S : ℝ) := by exact_mod_cast hS
  have hSD : 0 < (S : ℝ) * D := mul_pos hs hd
  have hcert' : (S : ℝ) * D < (10^10 : ℝ) * (scaledPrivacyRunNumer D T P Q L R S lo hi : ℝ) := by
    exact_mod_cast hcert
  have hP0 := ScaledInterval.ratio_contains (P := P) hD hL
  have hQ0 := ScaledInterval.ratio_contains (P := Q) hD hL
  have hT' := (Nat.sub_le T lo).trans_lt hT
  have hA := ScaledInterval.mul_contains hD (ScaledInterval.pow_contains hD hP0 hlo')
    (ScaledInterval.pow_contains hD hQ0 hT')
  have hB := ScaledInterval.mul_contains hD (ScaledInterval.pow_contains hD hQ0 hlo')
    (ScaledInterval.pow_contains hD hP0 hT')
  calc
    _ < (scaledPrivacyRunNumer D T P Q L R S lo hi : ℝ) / ((S : ℝ) * D) := by
      apply (div_lt_div_iff₀ (by positivity) hSD).mpr
      simpa [mul_comm (scaledPrivacyRunNumer D T P Q L R S lo hi : ℝ)] using hcert'
    _ ≤ ∑ j ∈ Finset.range (hi-lo), curveLayer T ε u (lo+j) := by
      unfold scaledPrivacyRunNumer
      rw [← Nat.choose_eq_descFactorial_div_factorial]
      exact scaledPrivacyRun_le hp hq hD hP hQ hL hS hR (by omega) hA hB
    _ ≤ _ := by
      rw [← Finset.sum_Ico_eq_sum_range]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj => Finset.mem_range.mpr ((Finset.mem_Ico.mp hj).2.trans_le hhi))
        (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _))

/-- Soundness for a consecutive run with independently certified initial intervals. -/
theorem privacyCurve_gt_of_seededRunCert {D T P Q R S L lo hi : ℕ} {ε u : ℝ}
    {A B : ScaledInterval}
    (hp : truthProb u = (P : ℝ) / L) (hq : 1 - truthProb u = (Q : ℝ) / L)
    (hD : 0 < D) (hP : 0 < P) (hQ : 0 < Q) (hL : 0 < L) (hS : 0 < S)
    (hR : Real.exp ε ≤ (R : ℝ) / S) (hhi : hi ≤ T + 1) (hlo : lo ≤ hi)
    (hA : A.contains D (((P : ℝ) / L)^lo * ((Q : ℝ) / L)^(T-lo)))
    (hB : B.contains D (((Q : ℝ) / L)^lo * ((P : ℝ) / L)^(T-lo)))
    (hcert : S * D < 10^10 * scaledPrivacyRun D T P Q R S (hi-lo) lo (T.choose lo) A B) :
    (1 / 10^10 : ℝ) < privacyCurve T ε u := by
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  have hs : 0 < (S : ℝ) := by exact_mod_cast hS
  have hSD : 0 < (S : ℝ) * D := mul_pos hs hd
  let C := scaledPrivacyRun D T P Q R S (hi-lo) lo (T.choose lo) A B
  have hcert' : (S : ℝ) * D < (10^10 : ℝ) * (C : ℝ) := by exact_mod_cast hcert
  calc
    _ < (C : ℝ) / ((S : ℝ) * D) := by
      apply (div_lt_div_iff₀ (by positivity) hSD).mpr
      simpa [mul_comm (C : ℝ)] using hcert'
    _ ≤ ∑ j ∈ Finset.range (hi-lo), curveLayer T ε u (lo+j) :=
      scaledPrivacyRun_le hp hq hD hP hQ hL hS hR (by omega) hA hB
    _ ≤ _ := by
      rw [← Finset.sum_Ico_eq_sum_range]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj => Finset.mem_range.mpr ((Finset.mem_Ico.mp hj).2.trans_le hhi))
        (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _))

namespace ScaledInterval

/-- Cross-multiplied integer checks for the initial rational binomial weight. -/
theorem contains_probProduct_of_integer {D T P Q L i : ℕ} {A : ScaledInterval}
    (hD : 0 < D) (hL : 0 < L) (hi : i ≤ T)
    (hLow : A.lower * L^T ≤ D * (P^i * Q^(T-i)))
    (hHigh : D * (P^i * Q^(T-i)) ≤ A.upper * L^T) :
    A.contains D (((P : ℝ) / L)^i * ((Q : ℝ) / L)^(T-i)) := by
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  have hl : 0 < (L : ℝ)^T := by positivity
  unfold contains
  rw [div_pow, div_pow, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hi]
  constructor
  · apply (div_le_div_iff₀ hd hl).2
    rw [mul_comm _ (D : ℝ)]
    exact_mod_cast hLow
  · apply (div_le_div_iff₀ hl hd).2
    rw [mul_comm _ (D : ℝ)]
    exact_mod_cast hHigh

end ScaledInterval

/-- Compose a checked recurrence step with the certified suffix. -/
theorem scaledPrivacyRun_step_eq {D T P Q R S len i C C' term tail : ℕ}
    {A B A' B' : ScaledInterval}
    (hC : C * (T-i) / (i+1) = C')
    (hA : ScaledInterval.mul D A (ScaledInterval.ratio D P Q) = A')
    (hB : ScaledInterval.mul D B (ScaledInterval.ratio D Q P) = B')
    (hTerm : C * (S * A.lower - R * B.upper) = term)
    (hRest : scaledPrivacyRun D T P Q R S len (i+1) C' A' B' = tail) :
    scaledPrivacyRun D T P Q R S (len+1) i C A B = term + tail := by
  rw [scaledPrivacyRun, hC, hA, hB, hTerm, hRest]

/-- Exact binomial coefficient computed in short consecutive blocks. -/
def chooseBlock (T start : ℕ) : ℕ → ℕ → ℕ
  | 0, C => C
  | len+1, C => (chooseBlock T start len C) * (T - (start+len)) / (start+len+1)

theorem chooseBlock_eq (T start len : ℕ) :
    chooseBlock T start len (T.choose start) = T.choose (start+len) := by
  induction len with
  | zero => simp [chooseBlock]
  | succ len ih =>
    rw [chooseBlock, ih, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos _),
      Nat.add_assoc]

theorem choose_eq_of_block {T start len C C' : ℕ}
    (hC : T.choose start = C) (hBlock : chooseBlock T start len C = C') :
    T.choose (start+len) = C' :=
  (chooseBlock_eq T start len).symm.trans (by rw [hC, hBlock])

end Paper
