import Paper.Table2Certification

set_option autoImplicit false

namespace Paper

structure Table2IntegerData where
  columns : ℕ
  gainNumerator : ℕ
  gainDenominator : ℕ
  scale : ℕ
  densityNumerator : ℕ → ℕ

def Table2IntegerData.denominator (d : Table2IntegerData) : ℕ :=
  d.scale * d.gainDenominator ^ d.columns

def Table2IntegerData.rawProductNumerator (d : Table2IntegerData) (i : ℕ) : ℕ :=
  d.scale * (d.gainDenominator - d.gainNumerator) ^ i *
    (d.gainDenominator + d.gainNumerator) ^ (d.columns - i)

def Table2IntegerData.sumLayers (d : Table2IntegerData) (f : ℕ → ℕ → ℕ → ℤ) :
    ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, _, _, _ => 0
  | len+1, i, count, raw =>
      f i count raw + d.sumLayers f len (i+1) (count * (d.columns-i) / (i+1))
        (raw * (d.gainDenominator - d.gainNumerator) / (d.gainDenominator + d.gainNumerator))

theorem Table2IntegerData.rawProductNumerator_step (d : Table2IntegerData) {i : ℕ}
    (hi : i < d.columns) (hd : 0 < d.gainDenominator) :
    d.rawProductNumerator i * (d.gainDenominator - d.gainNumerator) /
      (d.gainDenominator + d.gainNumerator) = d.rawProductNumerator (i+1) := by
  have hs : d.columns - i = d.columns - (i+1) + 1 := by omega
  unfold rawProductNumerator
  rw [hs, pow_succ (d.gainDenominator + d.gainNumerator), pow_succ (d.gainDenominator - d.gainNumerator)]
  have he :
      d.scale * (d.gainDenominator - d.gainNumerator)^i *
        ((d.gainDenominator + d.gainNumerator)^(d.columns - (i+1)) *
          (d.gainDenominator + d.gainNumerator)) * (d.gainDenominator - d.gainNumerator) =
      (d.scale * ((d.gainDenominator - d.gainNumerator)^i * (d.gainDenominator - d.gainNumerator)) *
        (d.gainDenominator + d.gainNumerator)^(d.columns - (i+1))) *
          (d.gainDenominator + d.gainNumerator) := by ring
  rw [he]
  exact Nat.mul_div_cancel _ (by omega)

theorem Table2IntegerData.sumLayers_eq (d : Table2IntegerData) (f : ℕ → ℕ → ℕ → ℤ)
    (hd : 0 < d.gainDenominator) {len i : ℕ} (hi : i+len ≤ d.columns+1) :
    d.sumLayers f len i (d.columns.choose i) (d.rawProductNumerator i) =
      ∑ j ∈ Finset.range len, f (i+j) (d.columns.choose (i+j)) (d.rawProductNumerator (i+j)) := by
  induction len generalizing i with
  | zero => simp [sumLayers]
  | succ len ih =>
    rw [sumLayers, Finset.sum_range_succ']
    by_cases hl : len = 0
    · subst len
      simp [sumLayers]
    · have hc : d.columns.choose i * (d.columns-i) / (i+1) = d.columns.choose (i+1) := by
        rw [← Nat.choose_succ_right_eq]
        exact Nat.mul_div_cancel _ (Nat.succ_pos _)
      rw [hc, d.rawProductNumerator_step (by omega) hd, ih (by omega)]
      have he (j : ℕ) : i + 1 + j = i + (j+1) := by omega
      simp only [Nat.add_zero, he]
      exact add_comm _ _

def Table2IntegerData.momentNumerator (d : Table2IntegerData) (j : ℕ) : ℤ :=
  d.sumLayers (fun i c a => (c : ℤ) * ((d.densityNumerator i : ℤ) - a) * (i : ℤ)^j)
    (d.columns+1) 0 1 (d.rawProductNumerator 0)

def Table2IntegerData.residualNumerator (d : Table2IntegerData) : ℤ :=
  d.sumLayers (fun i c a => (c : ℤ) * ((d.densityNumerator i : ℤ) - a)^2)
    (d.columns+1) 0 1 (d.rawProductNumerator 0)

def Table2IntegerData.boxCheck (d : Table2IntegerData) (bNum bDen rNum rDen : ℕ) : Bool :=
  (List.range (d.columns+1)).all fun i => decide
    (bNum * d.denominator ≤ bDen * d.densityNumerator i ∧
      (bDen * rDen) * d.densityNumerator i ≤ (rNum * bNum) * d.denominator)

noncomputable def Table2IntegerData.density (d : Table2IntegerData) (i : Fin (d.columns+1)) : ℝ :=
  (d.densityNumerator i.val : ℝ) / (d.denominator : ℝ)

noncomputable def Table2IntegerData.gain (d : Table2IntegerData) : ℝ :=
  (d.gainNumerator : ℝ) / (d.gainDenominator : ℝ)

theorem Table2IntegerData.productLayer_eq (d : Table2IntegerData) (hd : 0 < d.gainDenominator)
    (hμ : d.gainNumerator ≤ d.gainDenominator) (hs : 0 < d.scale)
    (i : Fin (d.columns+1)) :
    productLayerDensity d.columns d.gain i = (d.rawProductNumerator i.val : ℝ) / (d.denominator : ℝ) := by
  have hdR : (d.gainDenominator : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hsR : (d.scale : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have ha : 1 - d.gain = ((d.gainDenominator : ℝ) - d.gainNumerator) / d.gainDenominator := by
    unfold gain
    field_simp
  have hb : 1 + d.gain = ((d.gainDenominator : ℝ) + d.gainNumerator) / d.gainDenominator := by
    unfold gain
    field_simp
  unfold productLayerDensity
  rw [ha, hb, div_pow, div_pow, div_mul_div_comm, ← pow_add,
    Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]
  unfold rawProductNumerator denominator
  push_cast [Nat.cast_sub hμ]
  field_simp

theorem Table2IntegerData.box_of_check (d : Table2IntegerData)
    {bNum bDen rNum rDen : ℕ} (hbDen : 0 < bDen) (hrDen : 0 < rDen)
    (hd : 0 < d.denominator) (hcheck : d.boxCheck bNum bDen rNum rDen = true)
    (i : Fin (d.columns + 1)) :
    (bNum : ℝ) / bDen ≤ d.density i ∧
      d.density i ≤ ((rNum : ℝ) / rDen) * ((bNum : ℝ) / bDen) := by
  have hnR : 0 < (d.denominator : ℝ) := by exact_mod_cast hd
  have hbR : 0 < (bDen : ℝ) := by exact_mod_cast hbDen
  have hrR : 0 < (rDen : ℝ) := by exact_mod_cast hrDen
  have hi := List.all_eq_true.mp hcheck i.val (List.mem_range.mpr i.isLt)
  have hi' := of_decide_eq_true hi
  constructor
  · unfold density
    apply (div_le_div_iff₀ hbR hnR).2
    exact_mod_cast (by simpa only [mul_comm] using hi'.1 : bNum * d.denominator ≤ d.densityNumerator i.val * bDen)
  · unfold density
    rw [div_mul_div_comm]
    apply (div_le_div_iff₀ hnR (mul_pos hrR hbR)).2
    have h : (d.densityNumerator i.val : ℝ) * (rDen * bDen) ≤
        (rNum * bNum : ℝ) * d.denominator := by
      exact_mod_cast (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hi'.2 :
        d.densityNumerator i.val * (rDen * bDen) ≤ (rNum * bNum) * d.denominator)
    exact h

theorem Table2IntegerData.powerMoments_of_check (d : Table2IntegerData)
    (hd : 0 < d.gainDenominator) (hs : 0 < d.scale) (hμ : d.gainNumerator ≤ d.gainDenominator)
    {j : ℕ} (hj : d.momentNumerator j = 0) :
    (∑ i : Fin (d.columns+1), (d.columns.choose i.val : ℝ) * d.density i * (i.val : ℝ)^j) =
      ∑ i : Fin (d.columns+1), (d.columns.choose i.val : ℝ) * productLayerDensity d.columns d.gain i * (i.val : ℝ)^j := by
  have he := d.sumLayers_eq (fun i c a => (c : ℤ) * ((d.densityNumerator i : ℤ) - a) * (i : ℤ)^j) hd
    (i := 0) (len := d.columns+1) (by omega)
  simp only [Nat.zero_add, Nat.choose_zero_right] at he
  unfold momentNumerator at hj
  rw [he] at hj
  have h : (∑ i ∈ Finset.range (d.columns+1),
      (d.columns.choose i : ℝ) * ((d.densityNumerator i : ℝ) - d.rawProductNumerator i) * (i : ℝ)^j) = 0 := by
    exact_mod_cast hj
  unfold density
  simp_rw [d.productLayer_eq hd hμ hs]
  have hf (v : ℕ → ℕ) (i : Fin (d.columns+1)) :
      (d.columns.choose i.val : ℝ) * ((v i.val : ℝ) / d.denominator) * (i.val : ℝ)^j =
        ((d.columns.choose i.val : ℝ) * (v i.val : ℝ) * (i.val : ℝ)^j) / d.denominator := by ring
  simp only [hf, ← Finset.sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun i => (d.columns.choose i : ℝ) * (d.densityNumerator i : ℝ) * (i : ℝ)^j),
    Fin.sum_univ_eq_sum_range (fun i => (d.columns.choose i : ℝ) * (d.rawProductNumerator i : ℝ) * (i : ℝ)^j)]
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] at h
  rw [h]

theorem Table2IntegerData.residualEnergy_of_check (d : Table2IntegerData)
    (hd : 0 < d.gainDenominator) (hs : 0 < d.scale) (hμ : d.gainNumerator ≤ d.gainDenominator)
    {a b : ℕ} (hb : 0 < b)
    (h : d.residualNumerator * b ≤ (a : ℤ) * (d.denominator : ℤ)^2 * (2 : ℤ)^d.columns) :
    (∑ i : Fin (d.columns+1),
      (d.columns.choose i.val : ℝ) * (d.density i - productLayerDensity d.columns d.gain i)^2) /
      (2 : ℝ)^d.columns ≤ (a : ℝ) / b := by
  have hD : 0 < (d.denominator : ℝ) := by
    exact_mod_cast (Nat.mul_pos hs (pow_pos hd _) : 0 < d.denominator)
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  have he := d.sumLayers_eq (fun i c raw => (c : ℤ) * ((d.densityNumerator i : ℤ) - raw)^2) hd
    (i := 0) (len := d.columns+1) (by omega)
  simp only [Nat.zero_add, Nat.choose_zero_right] at he
  unfold residualNumerator at h
  rw [he] at h
  have hh : (∑ i ∈ Finset.range (d.columns+1),
      (d.columns.choose i : ℝ) * ((d.densityNumerator i : ℝ) - d.rawProductNumerator i)^2) * b ≤
      (a : ℝ) * (d.denominator : ℝ)^2 * (2 : ℝ)^d.columns := by exact_mod_cast h
  unfold density
  simp_rw [d.productLayer_eq hd hμ hs, ← sub_div, div_pow, ← mul_div_assoc, ← Finset.sum_div, div_div]
  rw [Fin.sum_univ_eq_sum_range (fun i =>
    (d.columns.choose i : ℝ) * ((d.densityNumerator i : ℝ) - d.rawProductNumerator i)^2)]
  apply (div_le_div_iff₀ (by positivity) hbR).2
  simpa only [mul_assoc] using hh

end Paper
