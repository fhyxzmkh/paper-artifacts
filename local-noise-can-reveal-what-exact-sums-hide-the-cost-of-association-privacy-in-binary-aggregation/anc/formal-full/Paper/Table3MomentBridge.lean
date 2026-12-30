import Paper.Table3Correction

open scoped BigOperators Polynomial

set_option autoImplicit false

namespace Paper

theorem table3_rawMass_sum_real {T h : ℕ} (hT : 6 ≤ T) :
    (∑ i ∈ Finset.range (T+1), (T.choose i : ℝ) * (table3RawNumer T h i : ℝ)) =
      ((7 * table3DensityScale T h : ℕ) : ℝ) * (2 : ℝ)^T := by
  have hBin : (∑ i ∈ Finset.range (T+1),
      ((T : ℝ) - 6)^i * ((T : ℝ) + 6)^(T-i) * (T.choose i : ℝ)) =
        (2 * (T : ℝ))^T := by
    rw [← add_pow, show (T : ℝ) - 6 + ((T : ℝ) + 6) = 2 * (T : ℝ) by ring]
  simp only [table3RawNumer, table3DensityScale, Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
    Nat.cast_sub hT, Nat.cast_ofNat]
  calc
    _ = (7 * ((6 : ℝ)^h * h.factorial)) *
        ∑ i ∈ Finset.range (T+1), ((T : ℝ) - 6)^i * ((T : ℝ) + 6)^(T-i) *
          (T.choose i : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [hBin, mul_pow]
      ring

theorem table3_correctedMass_sum_real {T h : ℕ} {corrections : List (ℕ × ℤ)} (hT : 6 ≤ T)
    (hCheck : table3MomentCheck T h corrections = true) :
    (∑ i ∈ Finset.range (T+1), (table3CorrectedMass T h corrections i : ℝ)) =
      ((7 * table3DensityScale T h : ℕ) : ℝ) * (2 : ℝ)^T := by
  have h := table3_powerMoments_of_check hCheck (j := 0) (Nat.zero_le _)
  simp only [pow_zero, mul_one] at h
  exact h.trans (table3_rawMass_sum_real hT)

theorem table3_polynomialMoments_of_check {T h : ℕ} {corrections : List (ℕ × ℤ)}
    (hCheck : table3MomentCheck T h corrections = true) (p : ℝ[X]) (hp : p.natDegree ≤ h) :
    (∑ i ∈ Finset.range (T+1), (table3CorrectedMass T h corrections i : ℝ) * p.eval (i : ℝ)) =
      ∑ i ∈ Finset.range (T+1), (T.choose i : ℝ) *
        (table3RawNumer T h i : ℝ) * p.eval (i : ℝ) := by
  have hSwap (x : ℕ → ℝ) :
      (∑ i ∈ Finset.range (T+1), x i * p.eval (i : ℝ)) =
        ∑ j ∈ Finset.range (h+1), p.coeff j * ∑ i ∈ Finset.range (T+1), x i * (i : ℝ)^j := by
    simp_rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hSwap, hSwap]
  apply Finset.sum_congr rfl
  intro j hj
  rw [table3_powerMoments_of_check hCheck (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]

theorem table3_layerCoefficients_of_check {T h : ℕ} {corrections : List (ℕ × ℤ)}
    (hCheck : table3MomentCheck T h corrections = true) {j : ℕ} (hj : j ≤ h) :
    (∑ i ∈ Finset.range (T+1), (table3CorrectedMass T h corrections i : ℝ) *
      (layerPolynomial T i).coeff j) =
      ∑ i ∈ Finset.range (T+1), (T.choose i : ℝ) *
        (table3RawNumer T h i : ℝ) * (layerPolynomial T i).coeff j := by
  have he (i : ℕ) (hi : i ∈ Finset.range (T+1)) :
      (layerPolynomial T i).coeff j = (layerMomentPolynomial T j).eval (i : ℝ) :=
    (layerMomentPolynomial_eval (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) j).symm
  calc
    _ = ∑ i ∈ Finset.range (T+1), (table3CorrectedMass T h corrections i : ℝ) *
        (layerMomentPolynomial T j).eval (i : ℝ) := by
      exact Finset.sum_congr rfl fun i hi => by rw [he i hi]
    _ = ∑ i ∈ Finset.range (T+1), (T.choose i : ℝ) *
        (table3RawNumer T h i : ℝ) * (layerMomentPolynomial T j).eval (i : ℝ) :=
      table3_polynomialMoments_of_check hCheck _
        ((layerMomentPolynomial_natDegree_le T j).trans hj)
    _ = _ := Finset.sum_congr rfl fun i hi => by rw [he i hi]

/-- The repaired row density relative to the uniform cube. -/
noncomputable def table3CorrectedDensity (T h : ℕ) (corrections : List (ℕ × ℤ))
    (k : Fin (T+1)) : ℝ :=
  (table3CorrectedMass T h corrections k.val : ℝ) /
    (((7 * table3DensityScale T h : ℕ) : ℝ) * (T.choose k.val : ℝ))

private theorem table3Scale_pos {T h : ℕ} (hT : 0 < T) : 0 < table3DensityScale T h := by
  unfold table3DensityScale
  positivity

theorem table3CorrectedDensity_bounds {T h : ℕ} {corrections : List (ℕ × ℤ)}
    (hT : 0 < T) (hCheck : table3NodeBoundsCheck T h corrections = true)
    (k : Fin (T+1)) : (1/7 : ℝ) ≤ table3CorrectedDensity T h corrections k ∧
      table3CorrectedDensity T h corrections k ≤ 7 := by
  have hb := table3CorrectedMass_bounds (table3NodeBounds_of_check hCheck) k.val
  have hs : 0 < (table3DensityScale T h : ℝ) := by exact_mod_cast table3Scale_pos (h := h) hT
  have hc : 0 < (T.choose k.val : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ k.isLt)
  have hpos : 0 < ((7 * table3DensityScale T h : ℕ) : ℝ) * (T.choose k.val : ℝ) := by
    push_cast
    positivity
  unfold table3CorrectedDensity
  constructor
  · apply (le_div_iff₀ hpos).mpr
    push_cast
    have h : (T.choose k.val : ℝ) * (table3DensityScale T h : ℝ) ≤
        (table3CorrectedMass T h corrections k.val : ℝ) := by exact_mod_cast hb.1
    convert h using 1
    ring
  · apply (div_le_iff₀ hpos).mpr
    push_cast
    have h : (table3CorrectedMass T h corrections k.val : ℝ) ≤
        (T.choose k.val : ℝ) * (49 * (table3DensityScale T h : ℝ)) := by exact_mod_cast hb.2
    convert h using 1
    ring

theorem table3CorrectedDensity_weighted {T h : ℕ} {corrections : List (ℕ × ℤ)}
    (hT : 0 < T) (k : Fin (T+1)) :
    (T.choose k.val : ℝ) * table3CorrectedDensity T h corrections k =
      (table3CorrectedMass T h corrections k.val : ℝ) / ((7 * table3DensityScale T h : ℕ) : ℝ) := by
  have hs : 0 < (table3DensityScale T h : ℝ) := by exact_mod_cast table3Scale_pos (h := h) hT
  have hc : 0 < (T.choose k.val : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ k.isLt)
  unfold table3CorrectedDensity
  push_cast
  field_simp [hs.ne', hc.ne']

theorem table3CorrectedDensity_normalized {T h : ℕ} {corrections : List (ℕ × ℤ)}
    (hT : 6 ≤ T) (hCheck : table3MomentCheck T h corrections = true) :
    (∑ k : Fin (T+1), (T.choose k.val : ℝ) * table3CorrectedDensity T h corrections k) = (2 : ℝ)^T := by
  have hT' : 0 < T := by omega
  have hs : 0 < (table3DensityScale T h : ℝ) := by exact_mod_cast table3Scale_pos (h := h) hT'
  simp_rw [table3CorrectedDensity_weighted hT']
  rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun i => (table3CorrectedMass T h corrections i : ℝ)),
    table3_correctedMass_sum_real hT hCheck]
  push_cast
  field_simp [hs.ne']

/-- The exact integer certificate gives a normalized layer mask with the
frozen likelihood interval and pure privacy budget. -/
theorem table3_certified_mask {T h : ℕ} {corrections : List (ℕ × ℤ)}
    (hT : 6 ≤ T) (hBounds : table3NodeBoundsCheck T h corrections = true)
    (hMom : table3MomentCheck T h corrections = true) :
    ∃ q : MaskLaw T, PureLDP q.channel 4 ∧
      ∀ u, q.density u = table3CorrectedDensity T h corrections (layerIndex u) := by
  have hT' : 0 < T := by omega
  let f := table3CorrectedDensity T h corrections
  have hD (k : Fin (T+1)) := table3CorrectedDensity_bounds hT' hBounds k
  have hf : ∀ k, 0 ≤ f k := fun k => (by norm_num : (0 : ℝ) ≤ 1/7).trans (hD k).1
  have hm := table3CorrectedDensity_normalized hT hMom
  have hε : (7 : ℝ) ≤ Real.exp 4 * (1/7 : ℝ) := by
    linarith [exactTable3_likelihood_bound]
  exact ⟨layerMask f hf hm,
    layerMask_pureLDP_of_bounds f hf hm _ _ 4 (fun k => (hD k).1) (fun k => (hD k).2) hε,
    layerMask_density f hf hm⟩

end Paper
