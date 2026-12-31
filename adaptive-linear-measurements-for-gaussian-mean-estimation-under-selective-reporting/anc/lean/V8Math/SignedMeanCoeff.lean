import V8Math.SignedCoeffBase
import V8Math.SignedQuadBound
import V8Math.SignedOmegaFirst
import V8Math.SignedFirstAbs

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace V8.RealModel
noncomputable section

theorem signed_group_omega_sharp {ε : ℝ} {h : ℝ → ℝ} (hh : BandShape h)
    (he : ε ∈ Ioc (0:ℝ) 1) (a : Fin 4 → ℝ) {d p : ℝ}
    (hp : p ∈ Icc (0:ℝ) (1/2)) (hp' : 0 < p) (ha : rowRead a a = 1) :
    |∫ z, signedWeight d p (rowRead a z) ∂SignedGroupLaw ε h| ≤
      ε*(capBiasUnit*(1-shapeBias h)*signedWeightSlope d p*(∑ i, |a i|)) +
      √(signedWeightVariance d p)*(√6*ε^2+2*ε^3+ε^4) := by
  let ω := fun z : Fin 4 → ℝ => signedWeight d p (rowRead a z)
  let P := gaussianRows (Fin 4)
  let I := signedWeightVariance d p
  let Δ := capBiasUnit*(1-shapeBias h)*signedWeightSlope d p*(∑ i, |a i|)
  have hpc : p ∈ Icc (0:ℝ) (3/4) := ⟨hp.1,hp.2.trans (by norm_num)⟩
  have hA : ∑ i, a i^2 = 1 := by simpa only [rowRead,sq] using ha
  have hP := signed_unit_read_reference hA
  have hm : Measurable ω := (signedWeight_meas d p).comp (rowRead_meas a)
  have hw : MemLp ω 2 P := by
    refine MemLp.of_bound hm.aestronglyMeasurable (capBiasUnit*√d) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]
    exact signedWeight_bound hpc _
  have h0 : (∫ z, ω z ∂P) = 0 := by
    have ho := preserved_integral hP (signedWeight_meas d p)
    exact ho.symm.trans (signed_weight_mean d hp)
  have hI : (∫ z, ω z^2 ∂P) = I := by
    have ho := preserved_integral hP ((signedWeight_meas d p).pow_const (2:ℕ))
    exact ho.symm.trans (signed_weight_second d hp)
  have h1 : |∫ z, ω z*signedDegree h 1 z ∂P| ≤ Δ := signed_omega_first_bound hh a hpc hp'
  have h2 := signed_cauchy_degree hh hw 2
  have h3 := signed_cauchy_degree hh hw 3
  have h4 := signed_cauchy_degree hh hw 4
  change (∫ z, ω z^2 ∂gaussianRows (Fin 4)) = I at hI
  rw [hI] at h2 h3 h4
  have h4s : √(4:ℝ) = 2 := by rw [show (4:ℝ) = (2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  norm_num [Nat.choose,h4s] at h2 h3 h4
  change |∫ z, ω z ∂SignedGroupLaw ε h| ≤ ε*Δ+_
  rw [signed_expect_expanded hh ⟨he.1.le,he.2⟩ (hw.integrable (by norm_num)),h0,zero_add]
  calc
    _ ≤ ε*|∫ z, ω z*signedDegree h 1 z ∂P| +
        ε^2*|∫ z, ω z*signedDegree h 2 z ∂P| +
        ε^3*|∫ z, ω z*signedDegree h 3 z ∂P| +
        ε^4*|∫ z, ω z*signedDegree h 4 z ∂P| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_nonneg (pow_nonneg he.1.le 4)]
      apply add_le_add _ le_rfl
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_nonneg (pow_nonneg he.1.le 3)]
      apply add_le_add _ le_rfl
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_pos he.1,abs_of_nonneg (sq_nonneg ε)]
    _ ≤ ε*Δ + ε^2*(√I*√6) + ε^3*(√I*2) + ε^4*√I :=
      add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 he.1.le)
        (mul_le_mul_of_nonneg_left h2 (sq_nonneg ε))) (mul_le_mul_of_nonneg_left h3 (pow_nonneg he.1.le 3)))
        (mul_le_mul_of_nonneg_left h4 (pow_nonneg he.1.le 4))
    _ = _ := by ring

theorem signed_mean_coeff_upper {ε : ℝ} {h : ℝ → ℝ} (hh : BandShape h)
    (he : ε ∈ Ioc (0:ℝ) 1) (a v : Fin 4 → ℝ)
    {d p : ℝ} (hp : p ∈ Icc (0:ℝ) (1/2)) (hp' : 0 < p)
    (ha : rowRead a a = 1) (hv : rowRead v v = 1) (hav : rowRead a v = 0)
    (hact : ∀ i, v i = 0 ∨ (a i)^2 = p) (hd : 0 ≤ d) (hsum : (∑ i, v i) = √d)
    (hβ : 0 ≤ shapeBias h) :
    let I := signedWeightVariance d p
    let c := capBiasUnit*√d
    let P := ∑ i, |a i|
    let L := signedWeightSlope d p
    signedMeanCoeff a v d p ε h ≤
      -I + (2+ε+c*(√6+2*ε+ε^2))*√I*ε^2 +
        (c^2*(1/((1-p^2)*√(1-p^2))-1) +
          ε*capBiasUnit*(√3*(c*(∑ i, |v i|)+L*P)+c*L*P))*(1-shapeBias h) := by
  intro I c PA L
  let P := gaussianRows (Fin 4)
  let K := signedWeightedTotal a v d p
  have hc : 0 ≤ c := mul_nonneg biasUnit_pos.le (Real.sqrt_nonneg _)
  have hβ' := (abs_le.mp hh.bias_bound).2
  have hpc : p ∈ Icc (0:ℝ) (3/4) := ⟨hp.1,hp.2.trans (by norm_num)⟩
  have hK : MemLp K 2 P := signed_weighted_total_lp a v hpc
  have hI : (∫ z, K z^2 ∂P) = I := (signed_total_reference_moments ha hv hav hp).2.1
  have h1 := signed_first_coeff_bound a v hpc ha hav hact hd hsum hh
  have h2 := signed_quadratic_coeff_bound hh a v hv (d := d) hpc hp'
  have h3 := signed_cauchy_degree hh hK 3
  have h4 := signed_cauchy_degree hh hK 4
  change (∫ z, K z^2 ∂gaussianRows (Fin 4)) = I at hI
  rw [hI] at h3 h4
  have h4s : √(4:ℝ) = 2 := by rw [show (4:ℝ) = (2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  norm_num [Nat.choose,h4s] at h3 h4
  have hω := signed_group_omega_sharp hh he a (d := d) hp hp' ha
  let W := ∫ z, signedWeight d p (rowRead a z) ∂SignedGroupLaw ε h
  have hβW : -(c*shapeBias h*W) ≤ c*|W| := by
    rw [← mul_neg]
    exact (mul_le_mul_of_nonneg_left (neg_le_abs W) (mul_nonneg hc hβ)).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hc hβ') (abs_nonneg _))
  have h₂ : (∫ z, K z*signedDegree h 2 z ∂P) ≤ _ :=
    (le_abs_self _).trans h2
  have h₃ : (∫ z, K z*signedDegree h 3 z ∂P) ≤ 2*√I :=
    (le_abs_self _).trans (h3.trans_eq (mul_comm _ _))
  have h₄ : (∫ z, K z*signedDegree h 4 z ∂P) ≤ √I := (le_abs_self _).trans h4
  rw [signed_mean_coeff_identity hh he a v hp ha hv hav]
  change
    (∫ z, K z*signedDegree h 1 z ∂P)+ε*(∫ z, K z*signedDegree h 2 z ∂P)+
      ε^2*(∫ z, K z*signedDegree h 3 z ∂P)+ε^3*(∫ z, K z*signedDegree h 4 z ∂P)-c*shapeBias h*W ≤ _
  have hω' := hβW.trans (mul_le_mul_of_nonneg_left hω hc)
  have hs2 := mul_le_mul_of_nonneg_left h₂ he.1.le
  have hs3 := mul_le_mul_of_nonneg_left h₃ (sq_nonneg ε)
  have hs4 := mul_le_mul_of_nonneg_left h₄ (pow_nonneg he.1.le 3)
  dsimp only [I,c,PA,L,W,K,P] at *
  linarith only [h1,hs2,hs3,hs4,hω']

theorem signed_mean_coeff_lower {ε : ℝ} {h : ℝ → ℝ} (hh : BandShape h)
    (he : ε ∈ Ioc (0:ℝ) 0.015) (a v : Fin 4 → ℝ)
    {d p : ℝ} (hp : p ∈ Icc (0:ℝ) (1/2))
    (ha : rowRead a a = 1) (hv : rowRead v v = 1) (hav : rowRead a v = 0)
    (hact : ∀ i, v i = 0 ∨ (a i)^2 = p) {m : ℕ}
    (hm : (Finset.univ.filter (fun i => v i ≠ 0)).card ≤ m)
    (hI : signedWeightVariance d p ≤ 0.19405) :
    -(√(signedWeightVariance d p)*(√(m:ℝ)+√6*ε+2*ε^2+ε^3)+
        (capBiasUnit*√d)*0.014) ≤ signedMeanCoeff a v d p ε h := by
  let P := gaussianRows (Fin 4)
  let K := signedWeightedTotal a v d p
  let I := signedWeightVariance d p
  let c := capBiasUnit*√d
  let W := ∫ z, signedWeight d p (rowRead a z) ∂SignedGroupLaw ε h
  have hc : 0 ≤ c := mul_nonneg biasUnit_pos.le (Real.sqrt_nonneg _)
  have hpc : p ∈ Icc (0:ℝ) (3/4) := ⟨hp.1,hp.2.trans (by norm_num)⟩
  have hK : MemLp K 2 P := signed_weighted_total_lp a v hpc
  have hI' : (∫ z, K z^2 ∂P) = I := (signed_total_reference_moments ha hv hav hp).2.1
  have h1 := signed_first_coeff_abs a v (d := d) hp ha hv hav hact hh hm
  have h2 := signed_cauchy_degree hh hK 2
  have h3 := signed_cauchy_degree hh hK 3
  have h4 := signed_cauchy_degree hh hK 4
  change (∫ z, K z^2 ∂gaussianRows (Fin 4)) = I at hI'
  rw [hI'] at h2 h3 h4
  have h4s : √(4:ℝ) = 2 := by rw [show (4:ℝ) = (2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  norm_num [Nat.choose,h4s] at h2 h3 h4
  have hω : |W| ≤ 0.014 := (signed_group_weight_bounds (by simpa only [rowRead,sq] using ha)
    hp hI hh ⟨he.1.le,he.2⟩).1
  have hω' : c*shapeBias h*W ≤ c*0.014 := by
    have h := mul_le_mul_of_nonneg_left
      ((mul_le_mul (hh.bias_bound) hω (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)) hc
    exact (le_abs_self _).trans (by simpa only [abs_mul,abs_of_nonneg hc,mul_assoc] using h)
  have hs1 := (abs_le.mp h1).1
  have hs2 := mul_le_mul_of_nonneg_left (abs_le.mp h2).1 he.1.le
  have hs3 := mul_le_mul_of_nonneg_left (abs_le.mp h3).1 (sq_nonneg ε)
  have hs4 := mul_le_mul_of_nonneg_left (abs_le.mp h4).1 (pow_nonneg he.1.le 3)
  rw [signed_mean_coeff_identity hh ⟨he.1,he.2.trans (by norm_num)⟩ a v hp ha hv hav]
  dsimp only [I,c,W,K,P] at *
  linarith only [hs1,hs2,hs3,hs4,hω']

end
end V8.RealModel
