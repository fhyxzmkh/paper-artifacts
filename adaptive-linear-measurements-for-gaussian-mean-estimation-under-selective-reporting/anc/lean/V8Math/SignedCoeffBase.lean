import V8Math.SignedReference
import V8Math.SignedExpectDeviation

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace V8.RealModel
noncomputable section

def signedCenteredTotal (a v : Fin 4 → ℝ) (d p ε : ℝ) (h : ℝ → ℝ) (z : Fin 4 → ℝ) :=
  (rowRead v z-capBiasUnit*√d*ε*shapeBias h)*signedWeight d p (rowRead a z)

def signedMeanCoeff (a v : Fin 4 → ℝ) (d p ε : ℝ) (h : ℝ → ℝ) :=
  (∫ z, signedCenteredTotal a v d p ε h z ∂SignedGroupLaw ε h)/ε

def signedSecondCoeff (a v : Fin 4 → ℝ) (d p ε : ℝ) (h : ℝ → ℝ) :=
  ∫ z, signedCenteredTotal a v d p ε h z^2 ∂SignedGroupLaw ε h

theorem signed_group_integrable {ε : ℝ} {h : ℝ → ℝ} (hh : BandShape h)
    (he : ε ∈ Icc (0:ℝ) 1) {f : (Fin 4 → ℝ) → ℝ} (hf : Integrable f (gaussianRows (Fin 4))) :
    Integrable f (SignedGroupLaw ε h) := by
  let M := fun z => tensorTerm 4 (shapeWeight ε h) z
  have hm : Measurable M := Finset.measurable_prod _ (fun i _ =>
    (hh.weightMeas ε).comp (measurable_pi_apply i))
  have hB : UniformBound M := by
    refine ⟨(1+ε)^4,by positivity,fun z => ?_⟩
    have hMz : 0 ≤ M z := Finset.prod_nonneg fun i _ => hh.nonneg he _
    rw [abs_of_nonneg hMz]
    have hu := signed_likelihood_deviation hh he z
    linarith only [(abs_le.mp hu).2]
  have hMn (z : Fin 4 → ℝ) : 0 ≤ M z := Finset.prod_nonneg fun i _ => hh.nonneg he _
  rw [signed_group_density hh he,
    integrable_withDensity_iff hm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hMn _)]
  simpa only [mul_comm] using hB.mul_integrable hm hf

theorem signed_degree_zero (h : ℝ → ℝ) (z : Fin 4 → ℝ) : signedDegree h 0 z = 1 := by
  simp [signedDegree,signedInteraction]

theorem signed_expect_expanded {ε : ℝ} {h : ℝ → ℝ} (hh : BandShape h)
    (he : ε ∈ Icc (0:ℝ) 1) {f : (Fin 4 → ℝ) → ℝ} (hf : Integrable f (gaussianRows (Fin 4))) :
    (∫ z, f z ∂SignedGroupLaw ε h) =
      (∫ z, f z ∂gaussianRows (Fin 4)) +
      ε*(∫ z, f z*signedDegree h 1 z ∂gaussianRows (Fin 4)) +
      ε^2*(∫ z, f z*signedDegree h 2 z ∂gaussianRows (Fin 4)) +
      ε^3*(∫ z, f z*signedDegree h 3 z ∂gaussianRows (Fin 4)) +
      ε^4*(∫ z, f z*signedDegree h 4 z ∂gaussianRows (Fin 4)) := by
  rw [signed_expect_degree_expansion hh he hf]
  norm_num [Finset.sum_range_succ,signed_degree_zero]

theorem signed_mean_coeff_identity {ε : ℝ} {h : ℝ → ℝ} (hh : BandShape h)
    (he : ε ∈ Ioc (0:ℝ) 1) (a v : Fin 4 → ℝ) {d p : ℝ}
    (hp : p ∈ Icc (0:ℝ) (1/2)) (ha : rowRead a a = 1) (hv : rowRead v v = 1)
    (hav : rowRead a v = 0) :
    signedMeanCoeff a v d p ε h =
      (∫ z, signedWeightedTotal a v d p z*signedDegree h 1 z ∂gaussianRows (Fin 4)) +
      ε*(∫ z, signedWeightedTotal a v d p z*signedDegree h 2 z ∂gaussianRows (Fin 4)) +
      ε^2*(∫ z, signedWeightedTotal a v d p z*signedDegree h 3 z ∂gaussianRows (Fin 4)) +
      ε^3*(∫ z, signedWeightedTotal a v d p z*signedDegree h 4 z ∂gaussianRows (Fin 4)) -
      (capBiasUnit*√d)*shapeBias h*(∫ z, signedWeight d p (rowRead a z) ∂SignedGroupLaw ε h) := by
  let c := capBiasUnit*√d
  let K := signedWeightedTotal a v d p
  let ω := fun z : Fin 4 → ℝ => signedWeight d p (rowRead a z)
  have hpc : p ∈ Icc (0:ℝ) (3/4) := ⟨hp.1,hp.2.trans (by norm_num)⟩
  have hc : 0 ≤ c := mul_nonneg biasUnit_pos.le (Real.sqrt_nonneg _)
  have hK : Integrable K (gaussianRows (Fin 4)) := signed_weighted_total_integrable a v hpc
  have mω : Measurable ω := (signedWeight_meas d p).comp (rowRead_meas a)
  have hω : Integrable ω (gaussianRows (Fin 4)) := by
    refine Integrable.of_bound mω.aestronglyMeasurable c (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]
    exact signedWeight_bound hpc _
  have hf (z : Fin 4 → ℝ) : signedCenteredTotal a v d p ε h z =
      K z-(c*ε*shapeBias h)*ω z := by
    simp only [signedCenteredTotal,K,signedWeightedTotal,c,ω]
    ring
  unfold signedMeanCoeff
  simp_rw [hf]
  rw [integral_sub (signed_group_integrable hh ⟨he.1.le,he.2⟩ hK)
    ((signed_group_integrable hh ⟨he.1.le,he.2⟩ hω).const_mul _),integral_const_mul,
    signed_expect_expanded hh ⟨he.1.le,he.2⟩ hK,(signed_total_reference_moments ha hv hav hp).1,
    zero_add]
  dsimp only [K,c,ω]
  field_simp [he.1.ne']

end
end V8.RealModel
