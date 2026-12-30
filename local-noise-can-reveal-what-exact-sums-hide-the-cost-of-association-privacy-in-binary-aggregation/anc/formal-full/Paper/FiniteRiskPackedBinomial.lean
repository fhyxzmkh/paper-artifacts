import Paper.FiniteRiskFloorConvolution
import Paper.LatticePackedPower
import Mathlib.Data.List.GetD

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace Paper.ScalarRisk

private def countBernoulli (n : ℕ) (u : ℝ) (i : ZMod (n+1)) : ℝ :=
  (if i = 0 then 1-u else 0) + if i = 1 then u else 0

private theorem countBernoulli_total (n : ℕ) (u : ℝ) : ∑ i, countBernoulli n u i = 1 := by
  simp [countBernoulli, Finset.sum_add_distrib]

private theorem cyclicConvolution_countBernoulli (n : ℕ) (u : ℝ) (q : ZMod (n+1) → ℝ)
    (i : ZMod (n+1)) :
    cyclicConvolution q (countBernoulli n u) i = (1-u)*q i + u*q (i-1) := by
  have h₀ (j : ZMod (n+1)) : i-j = 0 ↔ j = i := sub_eq_zero.trans eq_comm
  have h₁ (j : ZMod (n+1)) : i-j = 1 ↔ j = i-1 := by
    constructor
    · intro h
      calc
        j = i-(i-j) := by ring
        _ = i-1 := by rw [h]
    · rintro rfl
      ring
  simp [cyclicConvolution, countBernoulli, h₀, h₁, mul_add, Finset.sum_add_distrib, mul_ite, mul_comm]

private theorem cyclicConvolutionPower_countBernoulli (n a b m : ℕ)
    (hn : 0 < n) (hm : m ≤ n) (hab : 0 < a+b) (i : ZMod (n+1)) :
    cyclicConvolutionPower (countBernoulli n ((a : ℝ)/(a+b : ℕ))) m i =
      (binomialNumerator m a b i.val : ℝ) / ((a+b : ℕ) : ℝ)^m := by
  have hD : ((a+b : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hab.ne'
  have hu : 1 - (a : ℝ)/(a+b : ℕ) = (b : ℝ)/(a+b : ℕ) := by
    field_simp
    push_cast
    ring
  induction m generalizing i with
  | zero =>
    by_cases hi : i = 0
    · simp [hi, cyclicConvolutionPower, cyclicPointMass, binomialNumerator]
    · have h : 0 < i.val := Nat.pos_of_ne_zero fun h => hi ((ZMod.val_eq_zero i).1 h)
      simp [hi, cyclicConvolutionPower, cyclicPointMass, binomialNumerator, Nat.choose_eq_zero_of_lt h]
  | succ m ih =>
    rw [cyclicConvolutionPower, cyclicConvolution_countBernoulli, hu, ih (by omega), ih (by omega)]
    by_cases hi : i = 0
    · subst i
      rw [zero_sub, ZMod.val_neg_one, ZMod.val_zero, binomialNumerator_succ_zero]
      have hZero : binomialNumerator m a b n = 0 := by
        simp [binomialNumerator, Nat.choose_eq_zero_of_lt (show m < n by omega)]
      rw [hZero, pow_succ]
      push_cast
      field_simp
      simp
    · have hOne : (1 : ZMod (n+1)).val = 1 := ZMod.val_one'' (by omega)
      have hi₀ : 1 ≤ i.val := Nat.pos_of_ne_zero (fun h => hi ((ZMod.val_eq_zero i).1 h))
      have hPrev : (i-1).val = i.val-1 := by
        rw [ZMod.val_sub (hOne.symm ▸ hi₀), hOne]
      have hiEq : i.val = ((i-1).val)+1 := by omega
      conv_rhs => lhs; arg 1; rw [hiEq, binomialNumerator_succ_succ]
      rw [pow_succ, hPrev]
      push_cast
      rw [show i.val - 1 + 1 = i.val by omega]
      field_simp

private theorem roundedBernoulli_le (S a b : ℕ) (hS : 0 < S) (hab : 0 < a+b) :
    (↑(S*a/(a+b) : ℕ) : ℝ)/S ≤ (a : ℝ)/(a+b : ℕ) := by
  apply (div_le_div_iff₀ (by exact_mod_cast hS) (by exact_mod_cast hab)).2
  exact_mod_cast (Nat.div_mul_le_self (S*a) (a+b)).trans_eq (Nat.mul_comm S a)

private def packedBinomial (n a b p l m : ℕ) : ℕ :=
  let Q := (2 : ℕ)^p
  let B := (2 : ℕ)^(p+l)
  let pair := Q*b/(a+b) + (Q*a/(a+b))*B
  packedPowerLoop (n+1) p l pair Q m

private theorem packedBinomial_lower (n a b p l m : ℕ)
    (hn : 0 < n) (hab : 0 < a+b) (hl : 0 < l)
    (hMass : (2^p)^2 < 2^(p+l)-1) (hMask : (n+1)*(2^l-1) < 2^(p+l)-1) :
    PackedLowerMass (2^p) (2^(p+l)) (packedBinomial n a b p l m)
      (cyclicConvolutionPower (countBernoulli n ((a : ℝ)/(a+b : ℕ))) m) := by
  let f := countBernoulli n ((a : ℝ)/(a+b : ℕ))
  let Q := (2 : ℕ)^p
  let B := (2 : ℕ)^(p+l)
  let seed := Q*b/(a+b)+(Q*a/(a+b))*B
  have hQ : 0 < Q := pow_pos (by decide) _
  have hOne : (1 : ZMod (n+1)).val = 1 := ZMod.val_one'' (by omega)
  have h01 : (0 : ZMod (n+1)) ≠ 1 := fun h => by
    have := congrArg ZMod.val h
    simp only [ZMod.val_zero, hOne] at this
    omega
  have hPair : PackedLowerMass Q B seed (cyclicConvolutionPower f 1) := by
    rw [cyclicConvolutionPower, cyclicConvolutionPower, cyclicConvolution_pointMass]
    refine ⟨(fun i => (if i=0 then Q*b/(a+b) else 0) +
      if i=1 then Q*a/(a+b) else 0), ?_, ?_⟩
    · simp [seed, packCyclicDigits, add_mul, Finset.sum_add_distrib, ite_mul, hOne]
    · intro i
      by_cases h₀ : i=0
      · subst i
        have hU : 1 - (a : ℝ)/(a+b : ℕ) = (b : ℝ)/(a+b : ℕ) := by
          have hD : ((a+b : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hab.ne'
          field_simp
          push_cast
          ring
        have h : (↑(Q*b/(a+b) : ℕ) : ℝ)/Q ≤ 1-(a : ℝ)/(a+b : ℕ) := by
          rw [hU]
          simpa only [Nat.add_comm b a] using roundedBernoulli_le Q b a hQ (by omega)
        simpa [f, countBernoulli, h01] using h
      · by_cases h₁ : i=1
        · have h := roundedBernoulli_le Q a b hQ hab
          simpa [f, countBernoulli, h₀, h₁, h01.symm] using h
        · simp [f, countBernoulli, h₀, h₁]
  have hBase : PackedLowerMass Q B Q (cyclicConvolutionPower f 0) :=
    PackedLowerMass.base
  simpa [packedBinomial, f, Q, B, seed] using
    (packedPowerLoop_lower hl hMass hMask (countBernoulli_total n ((a : ℝ)/(a+b : ℕ))) m seed Q 1 0 hPair hBase)

/-- Lower approximations to normalized binomial coefficients via rounded packed powers. -/
def packedBinomialLowerList (n a b p l m : ℕ) : List ℕ :=
  let z := packedBinomial n a b p l m
  let w := p+l
  List.ofFn fun k : Fin (m+1) => (z >>> (w*k.val)) &&& ((2 : ℕ)^w-1)

theorem packedBinomialLowerList_length (n a b p l m : ℕ) :
    (packedBinomialLowerList n a b p l m).length = m+1 := by simp [packedBinomialLowerList]

theorem packedBinomialLowerList_scaled_le (n a b p l m : ℕ)
    (hn : 0 < n) (hm : m ≤ n) (hab : 0 < a+b) (hl : 0 < l)
    (hMass : (2^p)^2 < 2^(p+l)-1) (hMask : (n+1)*(2^l-1) < 2^(p+l)-1) (k : ℕ) :
    (a+b)^m * (packedBinomialLowerList n a b p l m).getD k 0 ≤ 2^p * binomialNumerator m a b k := by
  by_cases hk : k < m+1
  · obtain ⟨v,hv,hvL⟩ := packedBinomial_lower n a b p l m hn hab hl hMass hMask
    have hF := cyclicConvolutionPower_mass _ (countBernoulli_total n ((a : ℝ)/(a+b : ℕ))) m
    have hQ : 0 < (2 : ℕ)^p := pow_pos (by decide) _
    have hTotal := PackedLowerMass.unpacked_sum_le hQ hF hvL
    have hRad : (2 : ℕ)^p < 2^(p+l) := by
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    let i : ZMod (n+1) := (k : ZMod (n+1))
    have hi : i.val = k := ZMod.val_natCast_of_lt (by omega)
    have hB : 1 < (2 : ℕ)^(p+l) := one_lt_pow₀ (by decide) (by omega)
    have hDecode : (packedBinomialLowerList n a b p l m).getD k 0 = v i := by
      rw [List.getD_eq_getElem _ _ (by simpa only [packedBinomialLowerList_length] using hk)]
      simp only [packedBinomialLowerList, List.getElem_ofFn]
      rw [packedDigit_eq, hv, ← hi]
      exact packCyclicDigits_div_mod _ hB v (hTotal.trans_lt hRad) i
    have h := hvL i
    rw [cyclicConvolutionPower_countBernoulli n a b m hn hm hab, hi] at h
    have hCross := (div_le_div_iff₀ (by exact_mod_cast hQ : (0 : ℝ) < ((2 : ℕ)^p : ℕ))
      (pow_pos (by exact_mod_cast hab : (0 : ℝ) < ((a+b : ℕ) : ℝ)) m)).1 h
    rw [hDecode, Nat.mul_comm ((a+b)^m), Nat.mul_comm (2^p)]
    exact_mod_cast hCross
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [packedBinomialLowerList_length]; omega)]
    simp



private theorem packedBinomialLowerList_pack (n a b p l m : ℕ)
    (hn : 0 < n) (hm : m ≤ n) (hab : 0 < a+b) (hl : 0 < l)
    (hMass : (2^p)^2 < 2^(p+l)-1) (hMask : (n+1)*(2^l-1) < 2^(p+l)-1) :
    packMassList (2^(p+l)) (packedBinomialLowerList n a b p l m) =
      packedBinomial n a b p l m := by
  obtain ⟨v,hv,hvL⟩ := packedBinomial_lower n a b p l m hn hab hl hMass hMask
  have hF := cyclicConvolutionPower_mass _ (countBernoulli_total n ((a : ℝ)/(a+b : ℕ))) m
  have hQ : 0 < (2 : ℕ)^p := pow_pos (by decide) _
  have hTotal := PackedLowerMass.unpacked_sum_le hQ hF hvL
  have hRad : (2 : ℕ)^p < 2^(p+l) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hB : 1 < (2 : ℕ)^(p+l) := one_lt_pow₀ (by decide) (by omega)
  rw [packMassList_eq, hv]
  let P := Polynomial.ofCoeffList (packedBinomialLowerList n a b p l m)
  have hDeg : P.natDegree < n+1 :=
    ((degree_ofCoeffList_le m _ (packedBinomialLowerList_length n a b p l m).le).trans hm).trans_lt (by omega)
  change P.eval ((2 : ℕ)^(p+l)) = _
  rw [Polynomial.as_sum_range' P (n+1) hDeg, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial]
  rw [← Fin.sum_univ_eq_sum_range]
  unfold packCyclicDigits
  let e := (ZMod.finEquiv (n+1)).toEquiv
  refine Fintype.sum_equiv e _ _ fun k => ?_
  have hi : (e k).val = k.val := rfl
  rw [hi]
  congr 1
  unfold P
  rw [Polynomial.coeff_ofCoeffList]
  by_cases hk : k.val < m+1
  · rw [List.getD_eq_getElem _ _ (by simpa only [packedBinomialLowerList_length] using hk)]
    simp only [packedBinomialLowerList, List.getElem_ofFn]
    rw [packedDigit_eq, hv, ← hi]
    exact packCyclicDigits_div_mod _ hB v (hTotal.trans_lt hRad) (e k)
  · rw [List.getD_eq_default _ _ (by rw [packedBinomialLowerList_length]; omega)]
    have h := hvL (e k)
    rw [cyclicConvolutionPower_countBernoulli n a b m hn hm hab, hi] at h
    have hZero : binomialNumerator m a b k.val = 0 := by
      simp [binomialNumerator, Nat.choose_eq_zero_of_lt (show m < k.val by omega)]
    simp only [hZero, Nat.cast_zero, zero_div] at h
    have h' : (v (e k) : ℝ) ≤ 0 :=
            by simpa only [zero_mul] using (div_le_iff₀ (by exact_mod_cast hQ)).1 h
    exact Nat.eq_zero_of_le_zero (by exact_mod_cast h') |>.symm

def packedBinomialProduct (n a b p l : ℕ) (r : Fin (n+1)) : ℕ :=
  packedBinomial n a b p l r.val * packedBinomial n b a p l (n-r.val)

/-- Multiply the two already packed Bernoulli powers and read the count weights. -/
def packedBinomialProductRow (n a b p l : ℕ) (r : Fin (n+1)) : List ℕ :=
  let z := packedBinomialProduct n a b p l r
  let w := p+l
  List.ofFn fun k : Fin (n+1) => (z >>> (w*k.val)) &&& ((2 : ℕ)^w-1)

noncomputable def packedBinomialProductMass (n a b p l : ℕ) (r k : Fin (n+1)) : ℕ :=
  floorConvolvedMass (packedBinomialLowerList n a b p l r.val)
    (packedBinomialLowerList n b a p l (n-r.val)) k.val

theorem packedBinomialProductMass_scaled_le {n a b p l : ℕ} (hn : 0 < n)
    (hab : 0 < a+b) (hl : 0 < l)
    (hMass : (2^p)^2 < 2^(p+l)-1) (hMask : (n+1)*(2^l-1) < 2^(p+l)-1) (r k : Fin (n+1)) :
    (a+b)^n * packedBinomialProductMass n a b p l r k ≤ (2^p)^2 * integralCountMass n a b r k :=
  floorConvolvedMass_scaled_le r k _ _
    (packedBinomialLowerList_scaled_le n a b p l r.val hn (by omega) hab hl hMass hMask)
    (packedBinomialLowerList_scaled_le n b a p l (n-r.val) hn (by omega) (by omega) hl hMass hMask)

theorem packedBinomialProductRow_eq {n a b p l : ℕ} (hn : 0 < n)
    (hab : 0 < a+b) (hl : 0 < l)
    (hMass : (2^p)^2 < 2^(p+l)-1) (hMask : (n+1)*(2^l-1) < 2^(p+l)-1) (r : Fin (n+1)) :
    packedBinomialProductRow n a b p l r = List.ofFn (packedBinomialProductMass n a b p l r) := by
  let x := packedBinomialLowerList n a b p l r.val
  let y := packedBinomialLowerList n b a p l (n-r.val)
  have hx : ∀ i, (a+b)^r.val * x.getD i 0 ≤ 2^p*binomialNumerator r.val a b i :=
    packedBinomialLowerList_scaled_le n a b p l r.val hn (by omega) hab hl hMass hMask
  have hy : ∀ i, (b+a)^(n-r.val) * y.getD i 0 ≤ 2^p*binomialNumerator (n-r.val) b a i :=
    packedBinomialLowerList_scaled_le n b a p l (n-r.val) hn (by omega) (by omega) hl hMass hMask
  have hWidth : (∑ k : Fin (n+1), floorConvolvedMass x y k.val) < 2^(p+l) :=
    (floorConvolvedMass_total_le hab r x y hx hy).trans_lt (hMass.trans_le (Nat.sub_le _ _))
  have hRows := floorPackedRow_eq r x y (packedBinomialLowerList_length _ _ _ _ _ _).le
    (packedBinomialLowerList_length _ _ _ _ _ _).le (by omega : 0 < p+l) hWidth
  have hX : packMassList (2^(p+l)) x = packedBinomial n a b p l r.val :=
    packedBinomialLowerList_pack n a b p l r.val hn (by omega) hab hl hMass hMask
  have hY : packMassList (2^(p+l)) y = packedBinomial n b a p l (n-r.val) :=
    packedBinomialLowerList_pack n b a p l (n-r.val) hn (by omega) (by omega) hl hMass hMask
  change _ = List.ofFn (fun k : Fin (n+1) => floorConvolvedMass x y k.val)
  simpa only [floorPackedRow, packedBinomialProductRow, packedBinomialProduct, hX, hY] using hRows




theorem packedBinomialProduct_eq_pack {n a b p l : ℕ} (hn : 0 < n)
    (hab : 0 < a+b) (hl : 0 < l)
    (hMass : (2^p)^2 < 2^(p+l)-1) (hMask : (n+1)*(2^l-1) < 2^(p+l)-1) (r : Fin (n+1)) :
    packedBinomialProduct n a b p l r =
      packCyclicDigits (2^(p+l))
        (fun k : ZMod (n+1) => packedBinomialProductMass n a b p l r ⟨k.val,ZMod.val_lt k⟩) := by
  let x := packedBinomialLowerList n a b p l r.val
  let y := packedBinomialLowerList n b a p l (n-r.val)
  have hX : packMassList (2^(p+l)) x = packedBinomial n a b p l r.val :=
    packedBinomialLowerList_pack n a b p l r.val hn (by omega) hab hl hMass hMask
  have hY : packMassList (2^(p+l)) y = packedBinomial n b a p l (n-r.val) :=
    packedBinomialLowerList_pack n b a p l (n-r.val) hn (by omega) (by omega) hl hMass hMask
  unfold packedBinomialProduct
  rw [← hX, ← hY, packMassList_mul_eq_sum _ r x y (packedBinomialLowerList_length _ _ _ _ _ _).le
    (packedBinomialLowerList_length _ _ _ _ _ _).le]
  unfold packCyclicDigits
  let e := (ZMod.finEquiv (n+1)).toEquiv
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem packedBinomialProductMass_total_le {n a b p l : ℕ} (hn : 0 < n)
    (hab : 0 < a+b) (hl : 0 < l)
    (hMass : (2^p)^2 < 2^(p+l)-1) (hMask : (n+1)*(2^l-1) < 2^(p+l)-1) (r : Fin (n+1)) :
    (∑ k, packedBinomialProductMass n a b p l r k) ≤ (2^p)^2 := by
  exact floorConvolvedMass_total_le hab r _ _
    (packedBinomialLowerList_scaled_le n a b p l r.val hn (by omega) hab hl hMass hMask)
    (packedBinomialLowerList_scaled_le n b a p l (n-r.val) hn (by omega) (by omega) hl hMass hMask)


end Paper.ScalarRisk






