import Mathlib.Analysis.Complex.ExponentialBounds
import Paper.ApproxCurveRun
import Paper.ClippedProductArithmetic

open scoped BigOperators

set_option autoImplicit false

namespace Paper

private theorem cast_nat_sub_eq_positivePart (a b : ℕ) :
    ((a-b : ℕ) : ℝ) = max 0 ((a : ℝ) - b) := by
  by_cases h : b ≤ a
  · have hr : (b : ℝ) ≤ a := by exact_mod_cast h
    rw [Nat.cast_sub h, max_eq_right (sub_nonneg.mpr hr)]
  · have hn := Nat.le_of_not_ge h
    have hr : (a : ℝ) ≤ b := by exact_mod_cast hn
    rw [Nat.sub_eq_zero_of_le hn, Nat.cast_zero, max_eq_left (sub_nonpos.mpr hr)]

private theorem rawProbability_eq {T P Q L i : ℕ} (hi : i ≤ T) :
    ((P : ℝ)/L)^i * ((Q : ℝ)/L)^(T-i) =
      (clipRawNumerator T P Q i : ℝ)/(L : ℝ)^T := by
  unfold clipRawNumerator
  push_cast
  rw [div_pow, div_pow, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hi]

private theorem privacyCurve_layer_le_exactNumer {T P Q R S L i : ℕ} {ε u : ℝ}
    (hp : truthProb u = (P : ℝ)/L) (hq : 1-truthProb u = (Q : ℝ)/L)
    (hS : 0 < S) (hL : 0 < L) (hR : (R : ℝ)/S ≤ Real.exp ε) (hi : i ≤ T) :
    (T.choose i : ℝ) * max 0 (truthProb u ^ i * (1-truthProb u) ^ (T-i) -
        Real.exp ε * ((1-truthProb u)^i * (truthProb u)^(T-i))) ≤
      (privacyLayerNumer T P Q R S i : ℝ) / ((S : ℝ)*(L : ℝ)^T) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  let F := clipRawNumerator T P Q i
  let B := clipRawNumerator T Q P i
  have hD : 0 < (S : ℝ)*(L : ℝ)^T := by positivity
  have hquot : (((S : ℝ)*F - (R : ℝ)*B)/((S : ℝ)*(L : ℝ)^T)) =
      (F : ℝ)/(L : ℝ)^T - ((R : ℝ)/S) * ((B : ℝ)/(L : ℝ)^T) := by
    field_simp [hS'.ne', hL'.ne']
  rw [hq, hp, rawProbability_eq hi, rawProbability_eq hi]
  unfold privacyLayerNumer
  rw [← Nat.choose_eq_descFactorial_div_factorial, Nat.cast_mul, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [mul_assoc S, mul_assoc R]
  change max 0 ((F : ℝ)/(L : ℝ)^T - Real.exp ε * ((B : ℝ)/(L : ℝ)^T)) ≤
    ((S*F-R*B : ℕ) : ℝ)/((S : ℝ)*(L : ℝ)^T)
  rw [cast_nat_sub_eq_positivePart]
  push_cast
  rw [← max_div_div_right hD.le, zero_div, hquot]
  exact max_le_max_left _ (sub_le_sub_left (mul_le_mul_of_nonneg_right hR (by positivity)) _)

/-- Exact accumulation in a short consecutive part of the privacy profile. -/
def exactPrivacyUpperBand (T P Q R S : ℕ) : (len i coefficient U V : ℕ) → ℕ
  | 0, _, _, _, _ => 0
  | len+1, i, coefficient, U, V =>
      coefficient*(S*U-R*V) + exactPrivacyUpperBand T P Q R S len (i+1)
        (coefficient*(T-i)/(i+1)) (U*P/Q) (V*Q/P)

private theorem rawNumer_shift {T P Q i : ℕ} (hi : i < T) :
    clipRawNumerator T P Q i * P = clipRawNumerator T P Q (i+1) * Q := by
  have hs : T-i = T-(i+1)+1 := by omega
  unfold clipRawNumerator
  rw [hs, pow_succ Q, pow_succ P]
  ring

theorem exactPrivacyUpperBand_eq {T P Q R S i len : ℕ}
    (hP : 0 < P) (hQ : 0 < Q) (hi : i+len ≤ T+1) :
    exactPrivacyUpperBand T P Q R S len i (T.choose i)
        (clipRawNumerator T P Q i) (clipRawNumerator T Q P i) =
      ∑ j ∈ Finset.Ico i (i+len), privacyLayerNumer T P Q R S j := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have hLayer (j : ℕ) : privacyLayerNumer T P Q R S j =
      T.choose j * (S*clipRawNumerator T P Q j - R*clipRawNumerator T Q P j) := by
    rw [privacyLayerNumer, ← Nat.choose_eq_descFactorial_div_factorial]
    unfold clipRawNumerator
    simp only [mul_assoc]
  induction len generalizing i with
  | zero => simp [exactPrivacyUpperBand]
  | succ len ih =>
    by_cases hn : len = 0
    · subst len
      simp [exactPrivacyUpperBand, hLayer]
    · have hc : T.choose i*(T-i)/(i+1) = T.choose (i+1) := by
        rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos _)]
      have hu : clipRawNumerator T P Q i * P / Q = clipRawNumerator T P Q (i+1) := by
        rw [rawNumer_shift (show i<T by omega), Nat.mul_div_cancel _ hQ]
      have hv : clipRawNumerator T Q P i * Q / P = clipRawNumerator T Q P (i+1) := by
        rw [rawNumer_shift (show i<T by omega), Nat.mul_div_cancel _ hP]
      let f := privacyLayerNumer T P Q R S
      have hShift : (∑ j ∈ Finset.range len, f (i+1+j)) =
          ∑ j ∈ Finset.range len, f (i+(j+1)) := by
        exact Finset.sum_congr rfl fun j _ => congrArg f (by omega)
      rw [exactPrivacyUpperBand, hc, hu, hv, ih (by omega), Finset.sum_range_succ', Nat.add_zero, ← hLayer]
      change f i + (∑ j ∈ Finset.range len, f (i+1+j)) =
        (∑ j ∈ Finset.range len, f (i+(j+1))) + f i
      rw [hShift, Nat.add_comm (f i)]

private theorem rawNumer_mono {T P Q i j : ℕ} (hPQ : Q ≤ P) (hP : 0 < P)
    (hij : i ≤ j) (hj : j ≤ T) : clipRawNumerator T P Q i ≤ clipRawNumerator T P Q j := by
  have hflip (k : ℕ) (hk : k ≤ T) :
      clipRawNumerator T P Q k = clipRawNumerator T Q P (T-k) := by
    unfold clipRawNumerator
    rw [show T-(T-k)=k by omega]
    exact Nat.mul_comm _ _
  rw [hflip i (hij.trans hj), hflip j hj]
  exact clipRawNumerator_antitone hPQ hP (by omega) (by omega)

private theorem forwardBinomial_decay {T P Q i : ℕ} (hQ : 0 < Q) (hi : i<T)
    (hr : 4*(T-i)*P ≤ 3*(i+1)*Q) :
    4*(T.choose (i+1)*clipRawNumerator T P Q (i+1)) ≤
      3*(T.choose i*clipRawNumerator T P Q i) := by
  let F (j : ℕ) := T.choose j*clipRawNumerator T P Q j
  have he : F i*(T-i)*P = F (i+1)*(i+1)*Q := by
    calc
      _ = (T.choose i*(T-i))*(clipRawNumerator T P Q i*P) := by unfold F; ring
      _ = (T.choose (i+1)*(i+1))*(clipRawNumerator T P Q (i+1)*Q) := by
        rw [← Nat.choose_succ_right_eq, rawNumer_shift hi]
      _ = _ := by unfold F; ring
  change 4*F (i+1) ≤ 3*F i
  apply Nat.le_of_mul_le_mul_right (c := (i+1)*Q) _ (by positivity)
  calc
    _ = 4*(F (i+1)*(i+1)*Q) := by ring
    _ = 4*(F i*(T-i)*P) := by rw [he]
    _ = F i*(4*(T-i)*P) := by ring
    _ ≤ F i*(3*(i+1)*Q) := Nat.mul_le_mul_left _ hr
    _ = _ := by ring

private theorem geometricSuffix_sum_le (f : ℕ → ℕ) {j len : ℕ}
    (h : ∀ i, j ≤ i → i < j+len → 4*f (i+1) ≤ 3*f i) :
    (∑ i ∈ Finset.Ico j (j+len), f i) ≤ 4*f j := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  induction len generalizing j with
  | zero => simp
  | succ len ih =>
    have ih' := ih (j := j+1) (fun i hL hU => h i (by omega) (by omega))
    have hstep := h j le_rfl (by omega)
    have hShift : (∑ i ∈ Finset.range len, f (j+(i+1))) =
        ∑ i ∈ Finset.range len, f (j+1+i) := by
      exact Finset.sum_congr rfl fun i _ => congrArg f (by omega)
    rw [Finset.sum_range_succ', Nat.add_zero, hShift]
    omega

private theorem privacyLayerNumer_sum_le_exactBand {T P Q R S lo hi : ℕ}
    (hPQ : Q ≤ P) (hQ : 0 < Q) (hlo : lo ≤ hi) (hhi : hi ≤ T)
    (hZero : S*clipRawNumerator T P Q lo ≤ R*clipRawNumerator T Q P lo)
    (hTail : 4*(T-hi)*P ≤ 3*(hi+1)*Q) :
    (∑ i ∈ Finset.range (T+1), privacyLayerNumer T P Q R S i) ≤
      exactPrivacyUpperBand T P Q R S (hi-lo) lo (T.choose lo)
        (clipRawNumerator T P Q lo) (clipRawNumerator T Q P lo) +
      4*(S*(T.choose hi * clipRawNumerator T P Q hi)) := by
  have hP := hQ.trans_le hPQ
  let D := privacyLayerNumer T P Q R S
  let F (i : ℕ) := T.choose i * clipRawNumerator T P Q i
  have hPrefix : ∑ i ∈ Finset.range lo, D i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi' : i ≤ lo := Nat.le_of_lt (Finset.mem_range.mp hi)
    have hF := rawNumer_mono hPQ hP hi' (hlo.trans hhi)
    have hB := clipRawNumerator_antitone hPQ hP hi' (hlo.trans hhi)
    have h : S*clipRawNumerator T P Q i ≤ R*clipRawNumerator T Q P i :=
      (Nat.mul_le_mul_left S hF).trans (hZero.trans (Nat.mul_le_mul_left R hB))
    have hx : S*P^i*Q^(T-i) ≤ R*Q^i*P^(T-i) := by
      simpa only [clipRawNumerator, mul_assoc] using h
    unfold D privacyLayerNumer
    rw [Nat.sub_eq_zero_of_le hx, mul_zero]
  have hBand := exactPrivacyUpperBand_eq (T := T) (P := P) (Q := Q) (R := R) (S := S)
    (i := lo) (len := hi-lo) hP hQ (by omega)
  rw [Nat.add_sub_of_le hlo] at hBand
  have hGeometric : ∑ i ∈ Finset.Ico hi (T+1), F i ≤ 4*F hi := by
    rw [show T+1 = hi+(T+1-hi) by omega]
    apply geometricSuffix_sum_le
    intro i hil hiu
    by_cases hlt : i<T
    · apply forwardBinomial_decay hQ hlt
      calc
        _ ≤ 4*(T-hi)*P := by gcongr
        _ ≤ 3*(hi+1)*Q := hTail
        _ ≤ _ := by gcongr
    · have he : i = T := by omega
      subst i
      simp [F]
  have hSuffix : ∑ i ∈ Finset.Ico hi (T+1), D i ≤ 4*(S*F hi) := by
    calc
      _ ≤ ∑ i ∈ Finset.Ico hi (T+1), S*F i := by
        apply Finset.sum_le_sum
        intro i _
        unfold D F privacyLayerNumer clipRawNumerator
        rw [← Nat.choose_eq_descFactorial_div_factorial]
        calc
          _ ≤ T.choose i * (S*P^i*Q^(T-i)) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
          _ = _ := by ring
      _ = S*(∑ i ∈ Finset.Ico hi (T+1), F i) := (Finset.mul_sum _ _ _).symm
      _ ≤ S*(4*F hi) := Nat.mul_le_mul_left _ hGeometric
      _ = _ := by ring
  rw [hBand]
  change (∑ i ∈ Finset.range (T+1), D i) ≤ (∑ i ∈ Finset.Ico lo hi, D i) + 4*(S*F hi)
  have h₁ := Finset.sum_range_add_sum_Ico D hlo
  have h₂ := Finset.sum_range_add_sum_Ico D (show hi ≤ T+1 by omega)
  omega

/-- Upper-profile certificate retaining one exact interval of binomial layers and
bounding the omitted upper tail by four times its first probability mass. -/
theorem privacyCurve_le_of_exactBand {T P Q R S L lo hi : ℕ} {ε u : ℝ}
    (hp : truthProb u = (P : ℝ)/L) (hq : 1-truthProb u = (Q : ℝ)/L)
    (hPQ : Q ≤ P) (hQ : 0 < Q) (hL : 0 < L) (hS : 0 < S)
    (hR : (R : ℝ)/S ≤ Real.exp ε) (hlo : lo ≤ hi) (hhi : hi ≤ T)
    (hZero : S*clipRawNumerator T P Q lo ≤ R*clipRawNumerator T Q P lo)
    (hTail : 4*(T-hi)*P ≤ 3*(hi+1)*Q)
    (hCert : 10^10 * (exactPrivacyUpperBand T P Q R S (hi-lo) lo (T.choose lo)
      (clipRawNumerator T P Q lo) (clipRawNumerator T Q P lo) +
      4*(S*(T.choose hi * clipRawNumerator T P Q hi))) ≤ S*L^T) :
    privacyCurve T ε u ≤ 1/10^10 := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hD : 0 < (S : ℝ)*(L : ℝ)^T := by positivity
  have hBound := privacyLayerNumer_sum_le_exactBand hPQ hQ hlo hhi hZero hTail
  have hFull := (Nat.mul_le_mul_left (10^10) hBound).trans hCert
  have hU : ((10^10 : ℕ) : ℝ) *
      (∑ i ∈ Finset.range (T+1), (privacyLayerNumer T P Q R S i : ℝ)) ≤
      (S : ℝ)*(L : ℝ)^T := by exact_mod_cast hFull
  calc
    _ ≤ ∑ i ∈ Finset.range (T+1),
        (privacyLayerNumer T P Q R S i : ℝ) / ((S : ℝ)*(L : ℝ)^T) := by
      unfold privacyCurve
      exact Finset.sum_le_sum fun i hi =>
        privacyCurve_layer_le_exactNumer hp hq hS hL hR (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    _ ≤ 1/10^10 := by
      rw [← Finset.sum_div]
      apply (div_le_div_iff₀ hD (by positivity)).2
      push_cast at hU
      rw [show (10 : ℝ)^10 = (10000000000 : ℝ) by norm_num, one_mul, mul_comm]
      exact hU

def approxExpLowerNumerator (ε : ℕ) : ℕ := 27182818283^ε

def approxExpLowerDenominator (ε : ℕ) : ℕ := 10000000000^ε

theorem approxExpLower_le_exp (ε : ℕ) :
    (approxExpLowerNumerator ε : ℝ) / approxExpLowerDenominator ε ≤ Real.exp ε := by
  unfold approxExpLowerNumerator approxExpLowerDenominator
  push_cast
  rw [← div_pow, show (ε : ℝ) = (ε : ℝ)*1 by ring, Real.exp_natCast_mul]
  rw [show (27182818283 : ℝ)/10000000000 = (2.7182818283 : ℝ) by norm_num]
  exact pow_le_pow_left₀ (by positivity) Real.exp_one_gt_d9.le _

end Paper
