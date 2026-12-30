import Paper.ScalarRisk.Count

set_option autoImplicit false

namespace Paper.ScalarRisk

private def hit (b : Bool) : ℝ := if b then 1 else 0

private noncomputable def centered (g : ℝ) (x y : Bool) : ℝ :=
  hit y - ((1 - g) / 2 + g * hit x)

private noncomputable def centeredSum {n : ℕ} (g : ℝ) (x y : Bits n) : ℝ :=
  ∑ i, centered g (x i) (y i)

private theorem centered_mean (g : ℝ) (x : Bool) :
    ∑ y, transition g x y * centered g x y = 0 := by
  cases x <;> simp [transition, centered, hit] <;> ring

private theorem centered_second_moment (g : ℝ) (x : Bool) :
    ∑ y, transition g x y * centered g x y ^ 2 = (1 - g ^ 2) / 4 := by
  cases x <;> simp [transition, centered, hit] <;> ring

private def bitsCons (n : ℕ) : Bool × Bits n ≃ Bits (n + 1) where
  toFun p := Fin.cons p.1 p.2
  invFun y := (y 0, Fin.tail y)
  left_inv p := by simp
  right_inv y := Fin.cons_self_tail y

private theorem sum_bitWeight_succ {n : ℕ} (g : ℝ) (x : Bits (n + 1))
    (f : Bits (n + 1) → ℝ) :
    ∑ y, bitWeight g x y * f y = ∑ b, transition g (x 0) b *
      ∑ y : Bits n, bitWeight g (Fin.tail x) y * f (Fin.cons b y) := by
  rw [← Fintype.sum_equiv (bitsCons n)
    (fun p => bitWeight g x (Fin.cons p.1 p.2) * f (Fin.cons p.1 p.2)) _
    (fun _ => rfl), Fintype.sum_prod_type]
  simp only [bitWeight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]
  simp_rw [Finset.mul_sum, mul_assoc]

private theorem centered_sum_moments {n : ℕ} (g : ℝ) (x : Bits n) :
    (∑ y, bitWeight g x y * centeredSum g x y) = 0 ∧
      (∑ y, bitWeight g x y * centeredSum g x y ^ 2) = n * ((1 - g ^ 2) / 4) := by
  induction n with
  | zero => simp [centeredSum]
  | succ n ih =>
    obtain ⟨hme, hs⟩ := ih (Fin.tail x)
    have hcons (b : Bool) (v : Bits n) :
        centeredSum g x (Fin.cons b v) = centered g (x 0) b + centeredSum g (Fin.tail x) v := by
      simp [centeredSum, Fin.sum_univ_succ, Fin.tail]
    constructor
    · rw [sum_bitWeight_succ]
      simp_rw [hcons, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, bitWeight_sum, one_mul, hme,
        add_zero]
      exact centered_mean g (x 0)
    · rw [sum_bitWeight_succ]
      have hsq (b : Bool) :
          (∑ v : Bits n, bitWeight g (Fin.tail x) v * (centered g (x 0) b +
              centeredSum g (Fin.tail x) v)^2) =
            centered g (x 0) b ^ 2 + n * ((1 - g ^ 2) / 4) := by
        calc
          _ = (∑ v : Bits n, bitWeight g (Fin.tail x) v * centered g (x 0) b ^ 2) +
                2 * centered g (x 0) b * (∑ v : Bits n, bitWeight g (Fin.tail x) v *
                  centeredSum g (Fin.tail x) v) +
                ∑ v : Bits n, bitWeight g (Fin.tail x) v * centeredSum g (Fin.tail x) v ^ 2 := by
              simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro v _
              ring
          _ = _ := by rw [← Finset.sum_mul, bitWeight_sum, one_mul, hme, mul_zero, add_zero, hs]
      simp only [hcons, hsq, mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, transition_sum, one_mul, centered_second_moment]
      push_cast
      ring

private theorem bitCount_eq_sum_hit {n : ℕ} (x : Bits n) :
    ((bitCount x).val : ℝ) = ∑ i, hit (x i) := by
  have h (i : Fin n) : hit (x i) = if x i = true then 1 else 0 := by cases x i <;> rfl
  simp only [h, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rfl

private theorem centeredSum_eq_count {n : ℕ} (g : ℝ) (x y : Bits n) :
    centeredSum g x y = ((bitCount y).val : ℝ) - (n * ((1 - g) / 2) + g * ((bitCount x).val : ℝ)) := by
  simp only [centeredSum, centered, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, bitCount_eq_sum_hit]

theorem count_centered_moments {n : ℕ} (g : ℝ) (x : Bits n) :
    let a := n * ((1 - g) / 2) + g * ((bitCount x).val : ℝ)
    (∑ y, bitWeight g x y * (((bitCount y).val : ℝ) - a)) = 0 ∧
      (∑ y, bitWeight g x y * (((bitCount y).val : ℝ) - a)^2) = n * ((1-g^2)/4) := by
  simpa only [centeredSum_eq_count] using centered_sum_moments g x

noncomputable def invertGain (n : ℕ) (g : ℝ) (k : Fin (n + 1)) : ℝ :=
  (scalarTarget n k - (1 - g) / 2) / g

/-- The affine inverse report rule has the stated squared risk at every raw count. -/
theorem invertGain_squaredError {n : ℕ} (hn : 0 < n) {g : ℝ} (hg : g ≠ 0) (r : Fin (n + 1)) :
    squaredError (scalarMass n g) (scalarTarget n) (invertGain n g) r =
      (1 - g^2) / (4 * n * g^2) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  let x := representative r
  have hpoint (y : Bits n) :
      invertGain n g (bitCount y) - scalarTarget n r = centeredSum g x y / (n * g) := by
    rw [centeredSum_eq_count]
    simp only [x, bitCount_representative, invertGain, scalarTarget]
    field_simp
    ring
  unfold squaredError scalarMass
  rw [sum_countMass_mul]
  change (∑ y, bitWeight g x y * (invertGain n g (bitCount y) - scalarTarget n r)^2) = _
  simp_rw [hpoint, div_pow, ← mul_div_assoc]
  rw [← Finset.sum_div, (centered_sum_moments g x).2]
  field_simp

theorem Rn_le_inversion {n : ℕ} (hn : 0 < n) {g : ℝ}
    (hg : g ∈ Set.Icc (0 : ℝ) 1) (hg₀ : g ≠ 0) :
    Rn n g ≤ (1 - g^2) / (4 * n * g^2) := by
  apply (minimax_le _ _ (fun r k => countMass_nonneg hg (representative r) k) (invertGain n g)).trans
  apply worstError_le
  intro r
  exact (invertGain_squaredError hn hg₀ r).le

end Paper.ScalarRisk
