import Paper.SwapGuards
import Paper.SwapNormalize
import Paper.Boundaries

set_option autoImplicit false

namespace Paper

variable {T : ℕ}

noncomputable def swapSampleInterval (ε : ℝ) : ℝ := (Real.sqrt (1 + Real.exp ε))⁻¹

theorem swapSampleInterval_pos (ε : ℝ) : 0 < swapSampleInterval ε := by
  unfold swapSampleInterval
  positivity

theorem swapSampleInterval_sq_mul_exp_le (ε : ℝ) :
    swapSampleInterval ε ^ 2 * Real.exp ε ≤ 1 := by
  have hp : 0 < 1 + Real.exp ε := by positivity
  rw [swapSampleInterval, inv_pow, Real.sq_sqrt hp.le, inv_mul_eq_div]
  exact (div_le_one hp).2 (by linarith)

private theorem swap_normalized_moment (Q : Channel T) (v : Fin T → ℝ)
    {ε : ℝ} (hQ : PureLDP Q ε) {K j : ℕ} (hK : 0 < K) (hj : 0 < j) (hjK : j ≤ K)
    (x : Row T) :
    ∑ y, Q.weight x y * |rowProjection (normalizedDirection Q v K) y|^j ≤ Real.exp ε := by
  rcases (projectionScale_nonneg Q v K).eq_or_lt with hz | hp
  · simp only [rowProjection_normalizedDirection, ← hz, div_zero, abs_zero, zero_pow hj.ne',
      mul_zero, Finset.sum_const_zero]
    exact (Real.exp_pos ε).le
  · exact normalizedDirection_absMoment_le Q v hQ hK hjK hp x

/-- The finite interpolation estimate for each normalized projected cumulant. -/
theorem normalized_rowCumulant_swap_bound (Q : Channel T) (v : Fin T → ℝ) {ε : ℝ}
    (hQ : PureLDP Q ε) (I : Finset (Fin T)) (a b : Row T) {n L k : ℕ}
    (hn : 2 ≤ n) (hL : 0 < L) (hk : k ≤ L) (hD : D Q n ≤ 1/8) :
    |twoPairRealGap (fun i => projectionCumulant (fourSwappedMass Q I a b i)
      (rowProjection (normalizedDirection Q v (L+1))) k)| ≤
      (k.factorial : ℝ) * swapInterpolationConstant (swapSampleInterval ε)^L *
        (24 * D Q n * (n : ℝ)^((k : ℝ)/2-1) +
          4 * (swapTaylorConstant (Real.exp ε) * swapSampleInterval ε)^(L+1) *
          (n : ℝ)^(((k : ℝ)-(L : ℝ)-1)/2)) := by
  let θ := normalizedDirection Q v (L+1)
  let S := swapSampleInterval ε
  have hMom (i : Row T) (j : ℕ) (hj : 0 < j) (hjk : j ≤ L+1) :
      ∑ y, Q.weight i y * |rowProjection θ y|^j ≤ Real.exp ε :=
    swap_normalized_moment Q v hQ (by omega) hj hjk i
  have h2 (x : Row T) : ∑ y, Q.weight x y * (rowProjection θ y)^2 ≤ Real.exp ε := by
    simpa only [sq_abs] using hMom x 2 (by decide) (by omega)
  obtain ⟨hslit, hhalf, hgap⟩ := swap_characteristic_guards Q θ I a b hn (Real.exp_pos ε).le
    (swapSampleInterval_pos ε) (swapSampleInterval_sq_mul_exp_le ε) h2 hD
  have hDn : 0 ≤ D Q n := (D_mem_unitInterval Q n).1
  have h := projectionCumulant_gap_at_sampleSize (fourSwappedMass Q I a b) (rowProjection θ)
    (fun i => Q.mass (fourSwappedRows I a b i)) (fun i => Q.nonneg (fourSwappedRows I a b i))
    (show 0 < n by omega) hL (Real.exp_pos ε).le (swapSampleInterval_pos ε)
    (show 0 ≤ 12 * D Q n by positivity) hslit hhalf
    (fun i j hj hjk => hMom (fourSwappedRows I a b i) j hj hjk) hgap hk
  change _ ≤ (k.factorial : ℝ) * swapInterpolationConstant S^L * _
  convert h using 1
  ring

/-- The growing-order two-row bound for the paper's normalization at order 64h+1. -/
theorem normalized_rowCumulant_swap_growing (Q : Channel T) (v : Fin T → ℝ) {ε : ℝ}
    (hQ : PureLDP Q ε) (I : Finset (Fin T)) (a b : Row T) {n h k : ℕ}
    (hn : 2 ≤ n) (hh : 1 ≤ h) (hk : k ≤ h) (hD : D Q n ≤ 1/8) :
    |twoPairRealGap (fun i => projectionCumulant (fourSwappedMass Q I a b i)
      (rowProjection (normalizedDirection Q v (64*h+1))) k)| ≤
      swapGrowingConstant (Real.exp ε) (swapSampleInterval ε) 12 ^ h * (h : ℝ)^h *
        ((n : ℝ)^((h : ℝ)/2-1) * D Q n + (n : ℝ)^(-(31 : ℝ)*(h : ℝ))) := by
  let θ := normalizedDirection Q v (64*h+1)
  have hMom (i : Row T) (j : ℕ) (hj : 0 < j) (hjk : j ≤ 64*h+1) :
      ∑ y, Q.weight i y * |rowProjection θ y|^j ≤ Real.exp ε :=
    swap_normalized_moment Q v hQ (by omega) hj hjk i
  have h2 (x : Row T) : ∑ y, Q.weight x y * (rowProjection θ y)^2 ≤ Real.exp ε := by
    simpa only [sq_abs] using hMom x 2 (by decide) (by omega)
  obtain ⟨hslit, hhalf, hgap⟩ := swap_characteristic_guards Q θ I a b hn (Real.exp_pos ε).le
    (swapSampleInterval_pos ε) (swapSampleInterval_sq_mul_exp_le ε) h2 hD
  exact projectionCumulant_gap_growing (fourSwappedMass Q I a b) (rowProjection θ)
    (fun i => Q.mass (fourSwappedRows I a b i)) (fun i => Q.nonneg (fourSwappedRows I a b i))
    (show 0 < n by omega) hh (Real.exp_pos ε).le (swapSampleInterval_pos ε)
    (by norm_num : (0 : ℝ) ≤ 12) (D_mem_unitInterval Q n).1 hslit hhalf
    (fun i j hj hjk => hMom (fourSwappedRows I a b i) j hj hjk) hgap hk

end Paper
