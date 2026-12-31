import V8Math.ProxyAverage

open Real MeasureTheory
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace V8.RealModel
noncomputable section

/-- Centering the difference between the density score and the half log ratio gives
the factor m in the individual-read squared tangent remainder. -/
theorem projected_individual_score_variance {I : Type} [Fintype I] {P : Measure ℝ}
    [IsProbabilityMeasure P] {s ell : ℝ → ℝ} (hs : CenterTerm P s)
    (mell : Measurable ell) {e : ℝ} (he : ∀ x, |s x-ell x| ≤ e) :
    (∫ x, (((∑ i : I, s (x i)) + (Fintype.card I:ℝ)*(∫ u, ell u ∂P)) -
      (∑ i : I, ell (x i)))^2 ∂repetitions I P) ≤ (Fintype.card I:ℝ)*e^2 := by
  let d (x : ℝ) := s x-ell x
  let μ := ∫ u, d u ∂P
  let g (x : ℝ) := d x-μ
  have dm : Measurable d := hs.meas.sub mell
  have dlp : MemLp d 2 P :=
    MemLp.of_bound dm.aestronglyMeasurable e (ae_of_all _ fun u => by
      rw [Real.norm_eq_abs]
      exact he u)
  have di := dlp.integrable (by norm_num : (1:ENNReal) ≤ 2)
  have glp : MemLp g 2 P := dlp.sub (memLp_const μ)
  have hg : CenterTerm P g := by
    refine ⟨dm.sub measurable_const,glp,?_⟩
    change (∫ x, d x-μ ∂P) = 0
    rw [integral_sub di (integrable_const μ), integral_const, probReal_univ, one_smul]
    exact sub_self _
  have hell : MemLp ell 2 P := by
    convert hs.lp.sub dlp using 1
    funext u
    change ell u = s u - (s u-ell u)
    ring
  have hm : μ = -(∫ u, ell u ∂P) := by
    unfold μ d
    rw [integral_sub (hs.lp.integrable (by norm_num : (1:ENNReal) ≤ 2))
      (hell.integrable (by norm_num : (1:ENNReal) ≤ 2)),hs.zero,zero_sub]
  have hsq : (∫ x, g x^2 ∂P) = (∫ x, d x^2 ∂P) - μ^2 := by
    have heq (u : ℝ) : g u^2 = d u^2 - (2*μ)*d u + μ^2 := by unfold g; ring
    simp_rw [heq]
    have hlinear : Integrable (fun x => (2*μ)*d x) P := di.const_mul _
    have hsub : Integrable (fun x => d x^2-(2*μ)*d x) P := dlp.integrable_sq.sub hlinear
    rw [integral_add hsub (integrable_const (μ^2)),
      integral_sub dlp.integrable_sq hlinear,integral_const_mul,
      integral_const,probReal_univ,one_smul]
    change (∫ x, d x^2 ∂P) - (2*μ)*μ + μ^2 = _
    ring
  have hbound : (∫ x, d x^2 ∂P) ≤ e^2 := by
    have h := integral_mono dlp.integrable_sq (integrable_const (e^2)) fun u => by
      have h := pow_le_pow_left₀ (abs_nonneg (d u)) (he u) 2
      rwa [sq_abs] at h
    simpa only [integral_const,probReal_univ,one_smul] using h
  have hsum (x : I → ℝ) :
      ((∑ i : I, s (x i)) + (Fintype.card I:ℝ)*(∫ u, ell u ∂P)) -
        (∑ i : I, ell (x i)) = proxyDiagonal (fun _ _ => 1) g x := by
    unfold proxyDiagonal
    simp only [one_mul,g,d,hm,sub_neg_eq_add,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
  simp_rw [hsum]
  rw [proxy_diag_second _ hg]
  have hdiag : diagonalPrice (fun _ _ : I => (1:ℝ)) = (Fintype.card I:ℝ) := by
    simp [diagonalPrice]
  rw [hdiag,hsq]
  exact mul_le_mul_of_nonneg_left (by linarith only [hbound,sq_nonneg μ]) (Nat.cast_nonneg _)

end
end V8.RealModel
