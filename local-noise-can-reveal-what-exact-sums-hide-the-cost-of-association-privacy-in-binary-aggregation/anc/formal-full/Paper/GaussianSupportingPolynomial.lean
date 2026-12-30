import Paper.GaussianBodySupportLimit

set_option autoImplicit false

namespace Paper

open MeasureTheory Set Filter Topology Polynomial ProbabilityTheory
open scoped BigOperators Polynomial RealInnerProductSpace NNReal

theorem greatest_momentCurveGain_not_interior {k : ℕ} {K : Set (Fin k → ℝ)} {m : ℝ}
    (hm : IsGreatest (momentCurveGains K) m) : hermiteMomentCurve k m ∉ interior K := by
  intro hI
  have hN : K ∈ 𝓝 (hermiteMomentCurve k m) := mem_interior_iff_mem_nhds.mp hI
  have hc : (hermiteMomentCurve k) ⁻¹' K ∈ 𝓝 m :=
    (continuous_hermiteMomentCurve k).continuousAt.preimage_mem_nhds hN
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hc
  have hb : m+ε/2 ∈ Metric.ball m ε := by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    linarith
  have hmem : m+ε/2 ∈ momentCurveGains K :=
    ⟨add_nonneg hm.1.1 (by positivity),hball hb⟩
  linarith [hm.2 hmem]

theorem capacity_supporting_functional {k : ℕ} {R m : ℝ} (hR : 1 ≤ R)
    (hm : IsGreatest (momentCurveGains (gaussianMomentBody k R)) m) :
    ∃ l : StrongDual ℝ (Fin k → ℝ), ‖l‖ = 1 ∧
      l (hermiteMomentCurve k m) = compactSupport (gaussianMomentBody k R) l := by
  classical
  have hC := isCompact_gaussianMomentBody k R
  have hne := gaussianMomentBody_nonempty k hR
  by_contra! hnot
  apply greatest_momentCurveGain_not_interior hm
  refine mem_interior_of_strict_unit_compactSupport hC hne (convex_gaussianMomentBody k R) ?_
  intro l hl
  apply lt_of_le_of_ne _ (hnot l hl)
  exact (compactSupport_isGreatest hC hne l).2 ⟨hermiteMomentCurve k m,hm.1.2,rfl⟩

noncomputable def gaussianSupportPolynomial {k : ℕ} (l : StrongDual ℝ (Fin k → ℝ)) (b : ℝ) : ℝ[X] :=
  (∑ j : Fin k, l (Pi.single j 1) • realHermitePolynomial (j.val+1))-C b

theorem gaussianSupportPolynomial_degree_le {k : ℕ} (l : StrongDual ℝ (Fin k → ℝ)) (b : ℝ) :
    (gaussianSupportPolynomial l b).natDegree ≤ k := by
  unfold gaussianSupportPolynomial
  refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
  apply natDegree_sum_le_of_forall_le
  intro j _
  refine (natDegree_smul_le _ _).trans ((natDegree_map_le.trans (le_of_eq natDegree_hermite)).trans ?_)
  omega

theorem gaussianSupportPolynomial_ne_zero {k : ℕ} {l : StrongDual ℝ (Fin k → ℝ)} (hl : l ≠ 0) (b : ℝ) :
    gaussianSupportPolynomial l b ≠ 0 := by
  classical
  have h : ∃ j : Fin k, l (Pi.single j 1) ≠ 0 := by
    by_contra! h
    apply hl
    ext x
    rw [dual_apply_eq_sum_single]
    simp [h]
  intro hz
  have hn := hermite_sum_ne_constant (fun j => l (Pi.single j 1)) h b
  exact hn (sub_eq_zero.mp hz)

theorem hermiteObservable_sub_eq_supportPolynomial_ae {k : ℕ}
    (l : StrongDual ℝ (Fin k → ℝ)) (b : ℝ) :
    (fun x => l2LinearObservable (fun j : Fin k => gaussianHermiteL2 (j.val+1)) l x-b) =ᵐ[standardGaussian]
      fun x => (gaussianSupportPolynomial l b).eval x := by
  classical
  have h := l2LinearObservable_ae_eq_sum (fun j : Fin k => gaussianHermiteL2 (j.val+1)) l
  have hf : ∀ᵐ x ∂standardGaussian, ∀ j : Fin k,
      gaussianHermiteL2 (j.val+1) x = (realHermitePolynomial (j.val+1)).eval x :=
    Filter.eventually_all.mpr fun j => gaussianHermiteL2_ae _
  filter_upwards [h,hf] with x hx hfx
  rw [hx,gaussianSupportPolynomial,Polynomial.eval_sub,Polynomial.eval_C]
  congr 1
  change _ = (Polynomial.evalRingHom x) (∑ j : Fin k, l (Pi.single j 1) • realHermitePolynomial (j.val+1))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hfx j]
  change _ = (l (Pi.single j 1) • realHermitePolynomial (j.val+1)).eval x
  rw [Polynomial.smul_eq_C_mul,Polynomial.eval_mul,Polynomial.eval_C]

theorem gaussianSupportPolynomial_ae_nonzero {k : ℕ} {l : StrongDual ℝ (Fin k → ℝ)}
    (hl : l ≠ 0) (b : ℝ) : ∀ᵐ x ∂standardGaussian, (gaussianSupportPolynomial l b).eval x ≠ 0 := by
  have hC : Set.Countable {x : ℝ | (gaussianSupportPolynomial l b).eval x = 0} :=
    (Polynomial.finite_setOfPred_isRoot (gaussianSupportPolynomial_ne_zero hl b)).countable
  rw [ae_iff]
  apply gaussianReal_absolutelyContinuous (0 : ℝ) (show (1 : ℝ≥0) ≠ 0 by norm_num)
  simpa only [not_not] using hC.measure_zero (μ := (volume : Measure ℝ))

noncomputable def gaussianThresholdWeight (R : ℝ) (A : ℝ[X]) (x : ℝ) : ℝ :=
  if 0 < A.eval x then R else 1

theorem measurable_gaussianThresholdWeight (R : ℝ) (A : ℝ[X]) :
    Measurable (gaussianThresholdWeight R A) :=
  Measurable.ite (measurableSet_lt measurable_const A.continuous.measurable)
    measurable_const measurable_const

/-- The supporting polynomial determines every maximizing normalized weight
up to Gaussian-null sets. -/
theorem support_weight_eq_gaussianThresholdWeight {k : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {l : StrongDual ℝ (Fin k → ℝ)} (hl : l ≠ 0) {w : Lp ℝ 2 standardGaussian}
    (hw : w ∈ l2WeightBox standardGaussian R)
    (he : l (l2MomentVector standardGaussian (fun j : Fin k => gaussianHermiteL2 (j.val+1)) w)
      = compactSupport (gaussianMomentBody k R) l) :
    (fun x => w x) =ᵐ[standardGaussian]
      gaussianThresholdWeight R (gaussianSupportPolynomial l (compactSupport (gaussianMomentBody k R) l)) := by
  let b := compactSupport (gaussianMomentBody k R) l
  let f := l2LinearObservable (fun j : Fin k => gaussianHermiteL2 (j.val+1)) l
  let A := gaussianSupportPolynomial l b
  have hb : supportProfile standardGaussian R f b = 0 :=
    supportProfile_compactSupport_l2MomentBody _ hR l
  have he' : ⟪f,w⟫ = b*⟪constL2 standardGaussian 1,w⟫ := by
    rw [dual_l2MomentVector] at he
    exact (div_eq_iff (zero_lt_one.trans_le (l2_weight_denominator_ge_one standardGaussian hw)).ne').mp he
  filter_upwards [supportProfile_maximizer_ae f w hw hb he',
    hermiteObservable_sub_eq_supportPolynomial_ae l b,gaussianSupportPolynomial_ae_nonzero hl b]
    with x h hx hA
  change f x-b = A.eval x at hx
  by_cases hx' : 0 < A.eval x
  · rw [gaussianThresholdWeight,ite_eq_left hx']
    exact h.1 (by linarith)
  · have hneg : A.eval x < 0 := lt_of_le_of_ne (le_of_not_gt hx') hA
    rw [gaussianThresholdWeight,ite_eq_right hx']
    exact h.2 (by linarith)

end Paper

