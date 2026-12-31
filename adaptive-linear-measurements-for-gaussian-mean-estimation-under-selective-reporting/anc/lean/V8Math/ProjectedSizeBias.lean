import V8Math.ProjectedCurvatureLower
import V8Math.RawPairDensity

open Real MeasureTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 750000

namespace V8.RealModel
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D X : Ω → ℝ}

def projectedSizeBias (P : Measure Ω) (D : Ω → ℝ) :=
  P.withDensity (fun x => ENNReal.ofReal (D x^2/(∫ u, D u^2 ∂P)))

theorem projected_size_bias_density (mD : Measurable D) :
    ProjectedDensity id (projectedSizeBias P D) P (fun x => D x^2/(∫ u, D u^2 ∂P)) :=
  ⟨(mD.pow_const 2).div_const _,fun x => div_nonneg (sq_nonneg _) (integral_nonneg fun u => sq_nonneg _),
    by rw [Measure.map_id,projectedSizeBias]⟩

theorem projected_size_bias_prob (mD : Measurable D) (hi : Integrable (fun x => D x^2) P)
    (hn : 0 < ∫ x, D x^2 ∂P) : IsProbabilityMeasure (projectedSizeBias P D) := by
  constructor
  have h := (mD.pow_const (2:ℕ)).div_const (∫ u, D u^2 ∂P)
  unfold projectedSizeBias
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hi.div_const _)
      (ae_of_all _ fun _ => div_nonneg (sq_nonneg _) hn.le),
    integral_div,div_self hn.ne',ENNReal.ofReal_one]

theorem projected_size_bias_expect (mD : Measurable D) {G : Ω → ℝ} (mG : Measurable G) :
    (∫ w, G w ∂projectedSizeBias P D) = (∫ w, G w*D w^2 ∂P)/(∫ w, D w^2 ∂P) := by
  have h := (projected_size_bias_density (P := P) mD).expect measurable_id mG
  simp only [id_eq] at h
  rw [h,← integral_div]
  simp_rw [mul_div_assoc]

theorem projected_size_bias_memLp (mD : Measurable D) (mX : Measurable X)
    (hi : Integrable (fun x => X x^2*D x^2) P) : MemLp X 2 (projectedSizeBias P D) := by
  apply (memLp_two_iff_integrable_sq mX.aestronglyMeasurable).mpr
  unfold projectedSizeBias
  rw [integrable_withDensity_iff ((mD.pow_const (2:ℕ)).div_const _).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hpos : ∀ x, 0 ≤ D x^2/(∫ u, D u^2 ∂P) :=
    fun x => div_nonneg (sq_nonneg _) (integral_nonneg fun u => sq_nonneg _)
  convert hi.div_const (∫ u, D u^2 ∂P) using 1
  funext x
  simp only [ENNReal.toReal_ofReal (hpos x)]
  ring

/-- Apply Jensen's estimate under the law weighted by the squared exchange score. -/
theorem projected_size_bias_curvature_lower {θ ψ y Y M Q : ℝ}
    (hθ : |θ| ≤ 1) (hψ : ψ ≤ 0) (hY : -Y ≤ ψ-θ*y)
    (mD : Measurable D) (mX : Measurable X) (hi : Integrable (fun x => D x^2) P)
    (hn : 0 < ∫ x, D x^2 ∂P) (hxi : Integrable (fun x => X x^2*D x^2) P)
    (hmean : |∫ x, X x*D x^2 ∂P| ≤ M*(∫ x, D x^2 ∂P))
    (hquad : (∫ x, (X x+y)^2*D x^2 ∂P) ≤ Q*(∫ x, D x^2 ∂P)) :
    2*exp (-Y-M-3/2*Q)*(∫ x, D x^2 ∂P) ≤
      ∫ x, projectedCurvature θ ψ (X x+y)*D x^2 ∂P := by
  let _ := projected_size_bias_prob mD hi hn
  have hx := projected_size_bias_memLp mD mX hxi
  have hmean' : |∫ w, X w ∂projectedSizeBias P D| ≤ M := by
    rw [projected_size_bias_expect mD mX,abs_div,abs_of_pos hn]
    exact (div_le_iff₀ hn).mpr hmean
  have hquad' : (∫ w, (X w+y)^2 ∂projectedSizeBias P D) ≤ Q := by
    rw [projected_size_bias_expect mD ((mX.add_const y).pow_const 2)]
    exact (div_le_iff₀ hn).mpr hquad
  have h := projected_curvature_average_lower hθ hψ hY hx hmean' hquad'
  have hmC : Measurable (fun x => projectedCurvature θ ψ (X x+y)) := by
    have hc := continuous_iff_continuousAt.mpr
      (fun t => (projected_curvature_deriv θ ψ t).continuousAt)
    exact hc.measurable.comp (mX.add_const y)
  rw [projected_size_bias_expect mD hmC] at h
  exact (le_div_iff₀ hn).mp h

end
end V8.RealModel
