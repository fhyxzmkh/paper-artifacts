import Spectral

open MeasureTheory Real Filter Topology Finset
namespace Polar
noncomputable section

/-- Finite-dimensional trace information at ONE frequency, p = n+1.
For a real square Gaussian G with entry variance 1/p, A and B encode
the diagonals of t(t^2+GG*)^-1 and t(t^2+G*G)^-1, respectively.
C and D stand for expected G_ij F_ij and F_ij^2. -/
structure TraceData (n : ℕ) (t m K : ℝ) where
  Ω : Type
  [space : MeasurableSpace Ω]
  μ : Measure Ω
  A : Fin (n+1) → Ω → ℝ
  B : Fin (n+1) → Ω → ℝ
  C : Fin (n+1) → Fin (n+1) → ℝ
  D : Fin (n+1) → Fin (n+1) → ℝ
  same : ∀ w, ∑ i, A i w = ∑ j, B j w
  int : ∀ i j, Integrable (fun w => A i w * B j w) μ
  parts : ∀ i j, ((n:ℝ)+1) * C i j =
    (∫ w, A i w * B j w ∂μ) - D i j
  trace : (∑ i, ∑ j, C i j) = (n+1:ℝ) * (1-t*m)
  correction : (∑ i, ∑ j, D i j) ∈ Set.Icc 0 (K*((n:ℝ)+1))
  fluctuation : ((∫ w, (∑ i, A i w)^2 ∂μ) - (((n:ℝ)+1)*m)^2)
    ∈ Set.Icc 0 (K*((n:ℝ)+1))

theorem trace_defect {n : ℕ} {t m K : ℝ} (T : TraceData n t m K) :
    ∃ V W : ℝ, 0 ≤ V ∧ V ≤ K/(n+1:ℝ) ∧ 0 ≤ W ∧ W ≤ K/(n+1:ℝ) ∧
      1-t*m = m^2+V-W := by
  let := T.space
  let p := (n:ℝ)+1
  have hp : 0 < p := by unfold p; positivity
  have eq : p * (∑ i, ∑ j, T.C i j) =
      (∫ w, (∑ i, T.A i w)^2 ∂T.μ) - ∑ i, ∑ j, T.D i j := by
    have he (w) : (∑ i, T.A i w)^2 = ∑ i, ∑ j, T.A i w * T.B j w := by
      rw [sq]
      simp only [← mul_sum, ← sum_mul, T.same w]
    simp_rw [he]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => T.int i j))]
    simp_rw [show ∀ i, (∫ w, ∑ j, T.A i w * T.B j w ∂T.μ) =
        ∑ j, ∫ w, T.A i w * T.B j w ∂T.μ from
      fun i => integral_finsetSum _ (fun j _ => T.int i j)]
    unfold p
    simp only [mul_sum, T.parts, sum_sub_distrib]
  rw [T.trace] at eq
  refine ⟨((∫ w, (∑ i, T.A i w)^2 ∂T.μ) - (p*m)^2)/p^2,
    (∑ i, ∑ j, T.D i j)/p^2, div_nonneg T.fluctuation.1 (sq_nonneg _), ?_,
      div_nonneg T.correction.1 (sq_nonneg _), ?_, ?_⟩
  · change _ ≤ K/p
    field_simp
    rw [← mul_pow,mul_comm p K]
    exact T.fluctuation.2
  · change _ ≤ K/p
    field_simp
    rw [mul_comm p K]
    exact T.correction.2
  · change p * (p * _) = _ at eq
    field_simp
    linarith only [eq]

theorem trace_to_first_moment (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)]
    (hm : ∀ n, Integrable (fun x : ℝ => x^2) (ν n))
    (hb : ∀ n, (∫ x : ℝ, x^2 ∂ν n) ≤ 1)
    (data : ∀ t : ℝ, 0 < t → ∃ K : ℝ, ∀ n : ℕ, Nonempty (TraceData n t (axis (ν n) t) K)) :
    Tendsto (fun n => ∫ x, |x| ∂ν n) atTop (𝓝 (8/(3*π))) := by
  refine spectral_limit_of_trace ν hm hb ?_
  intro t ht
  obtain ⟨K,hK⟩ := data t ht
  exact ⟨K,fun n => trace_defect (hK n).some⟩

end
end Polar

#print axioms Polar.trace_defect
#print axioms Polar.trace_to_first_moment
