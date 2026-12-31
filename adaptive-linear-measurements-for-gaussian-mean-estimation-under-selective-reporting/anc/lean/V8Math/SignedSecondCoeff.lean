import V8Math.SignedCoeffBase
import V8Math.SignedVariancePiece

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace V8.RealModel
noncomputable section

theorem signed_degree_nonneg_upper {h : ℝ → ℝ} (hh : BandShape h) (j : ℕ)
    {f : (Fin 4 → ℝ) → ℝ} (hf : Integrable f (gaussianRows (Fin 4))) (hfn : ∀ z, 0 ≤ f z) :
    (∫ z, f z*signedDegree h j z ∂gaussianRows (Fin 4)) ≤
      (Nat.choose 4 j)*(∫ z, f z ∂gaussianRows (Fin 4)) := by
  have hb : UniformBound (signedDegree h j) :=
    ⟨Nat.choose 4 j,by positivity,signed_degree_bound hh j⟩
  rw [← integral_const_mul]
  exact integral_mono (hb.mul_integrable (signed_degree_meas hh j) hf) (hf.const_mul _)
    (fun z => (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (signed_degree_bound hh j z))
      (hfn z)).trans_eq (mul_comm _ _))

theorem signed_second_coeff_upper {ε : ℝ} {h : ℝ → ℝ} (hh : BandShape h)
    (he : ε ∈ Ioc (0:ℝ) 1) (a v : Fin 4 → ℝ)
    {d p : ℝ} (hp : p ∈ Icc (0:ℝ) (1/2)) (hp' : 0 < p)
    (ha : rowRead a a = 1) (hv : rowRead v v = 1) (hav : rowRead a v = 0) :
    let I := signedWeightVariance d p
    let c := capBiasUnit*√d
    let J := (1+ε)^4-1
    let PA := ∑ i, |a i|
    let PV := ∑ i, |v i|
    let L := signedWeightSlope d p
    signedSecondCoeff a v d p ε h ≤
      I*(1+6*ε^2+4*ε^3+ε^4+2*c*ε*J+c^2*ε^2*(1+J)) + ε*c^2*0.000134 +
        ε*capBiasUnit*(2*c^2*PV+2*c*L*PA+4*c^2)*(1-shapeBias h) := by
  intro I c J PA PV L
  let P := gaussianRows (Fin 4)
  let K := signedWeightedTotal a v d p
  let ω := fun z : Fin 4 → ℝ => signedWeight d p (rowRead a z)
  let β := shapeBias h
  let R := fun z => rowRead v z*ω z^2
  have hpc : p ∈ Icc (0:ℝ) (3/4) := ⟨hp.1,hp.2.trans (by norm_num)⟩
  have hc : 0 ≤ c := mul_nonneg biasUnit_pos.le (Real.sqrt_nonneg _)
  have he₀ := he.1.le
  have hJ : 0 ≤ J := sub_nonneg.mpr (one_le_pow₀ (by linarith [he.1]))
  have hRef := signed_total_reference_moments (d := d) ha hv hav hp
  have hI : (∫ z, K z^2 ∂P) = I := hRef.2.1
  have hI0 : 0 ≤ I := hI ▸ integral_nonneg (fun z => sq_nonneg (K z))
  have hK : Integrable (fun z => K z^2) P := (signed_weighted_total_lp a v hpc).integrable_sq
  have h1 := (le_abs_self _).trans (signed_variance_first_bound hh a v hv (d := d) hpc hp')
  have h2 := signed_degree_nonneg_upper hh 2 hK (fun z => sq_nonneg (K z))
  have h3 := signed_degree_nonneg_upper hh 3 hK (fun z => sq_nonneg (K z))
  have h4 := signed_degree_nonneg_upper hh 4 hK (fun z => sq_nonneg (K z))
  change (∫ z, K z^2 ∂gaussianRows (Fin 4)) = I at hI
  rw [hI] at h2 h3 h4
  norm_num [Nat.choose] at h2 h3 h4
  have hKact : (∫ z, K z^2 ∂SignedGroupLaw ε h) ≤
      I*(1+6*ε^2+4*ε^3+ε^4) + ε*c^2*0.000134 +
        ε*capBiasUnit*(2*c^2*PV+2*c*L*PA+4*c^2)*(1-β) := by
    rw [signed_expect_expanded hh ⟨he.1.le,he.2⟩ hK,hI]
    have hs1 := mul_le_mul_of_nonneg_left h1 he.1.le
    have hs2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ε)
    have hs3 := mul_le_mul_of_nonneg_left h3 (pow_nonneg he.1.le 3)
    have hs4 := mul_le_mul_of_nonneg_left h4 (pow_nonneg he.1.le 4)
    dsimp only [c,PV,PA,L,β,K,P] at *
    linarith only [hs1,hs2,hs3,hs4]
  have hωmeas : Measurable ω := (signedWeight_meas d p).comp (rowRead_meas a)
  have hωsqB : UniformBound (fun z => ω z^2) := by
    refine ⟨c^2,sq_nonneg _,fun z => ?_⟩
    rw [abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (signedWeight_bound (d := d) hpc (rowRead a z)) 2
  have hRint : Integrable R P := hωsqB.mul_integrable (hωmeas.pow_const _)
    ((rowRead_lp standardG_memLp v).integrable (by norm_num))
  have hR0 : (∫ z, R z ∂P) = 0 := hRef.2.2.1
  have hRabs : (∫ z, |R z| ∂P) = capBiasUnit*I := by
    have heq (z : Fin 4 → ℝ) : |R z| = |rowRead v z| * ω z^2 := by
      unfold R
      rw [abs_mul,abs_of_nonneg (sq_nonneg (ω z))]
    simp_rw [heq]
    exact hRef.2.2.2
  have hRact : |∫ z, R z ∂SignedGroupLaw ε h| ≤ J*I := by
    have h := signed_expect_deviation hh ⟨he.1.le,he.2⟩ hRint
    rw [hR0,sub_zero,hRabs] at h
    refine h.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hI0 ?_) hJ)
    unfold capBiasUnit
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,(div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_d20])⟩
  have hωsq : Integrable (fun z => ω z^2) P := by
    refine Integrable.of_bound (hωmeas.pow_const (2:ℕ)).aestronglyMeasurable (c^2) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (signedWeight_bound (d := d) hpc (rowRead a z)) 2
  have hωI : (∫ z, ω z^2 ∂P) = I := by
    have hA : ∑ i, a i^2 = 1 := by simpa only [rowRead,sq] using ha
    exact (preserved_integral (signed_unit_read_reference hA)
      ((signedWeight_meas d p).pow_const (2:ℕ))).symm.trans (signed_weight_second d hp)
  have hωact : (∫ z, ω z^2 ∂SignedGroupLaw ε h) ≤ (1+J)*I := by
    have h := (signed_group_expect_nonneg hh ⟨he.1.le,he.2⟩ hωsq (fun z => sq_nonneg (ω z))).2
    rw [hωI] at h
    simpa only [J,show (1:ℝ)+((1+ε)^4-1) = (1+ε)^4 by ring] using h
  have heq (z : Fin 4 → ℝ) : signedCenteredTotal a v d p ε h z^2 =
      K z^2-(2*c*ε*β)*R z+(c*ε*β)^2*ω z^2 := by
    simp only [signedCenteredTotal,K,signedWeightedTotal,R,ω,c,β]
    ring
  have hβ : |β| ≤ 1 := hh.bias_bound
  have hx : -(2*c*ε*β*(∫ z, R z ∂SignedGroupLaw ε h)) ≤ 2*c*ε*J*I := by
    have h : -(β*(∫ z, R z ∂SignedGroupLaw ε h)) ≤ J*I := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      exact (mul_le_mul hβ hRact (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have he' := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*c*ε from by positivity)
    linarith only [he']
  have hy : (c*ε*β)^2*(∫ z, ω z^2 ∂SignedGroupLaw ε h) ≤ c^2*ε^2*(1+J)*I := by
    have hβ' : β^2 ≤ 1 := by
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hβ 2
    rw [mul_pow,mul_pow]
    calc
      _ ≤ c^2*ε^2*β^2*((1+J)*I) := mul_le_mul_of_nonneg_left hωact (by positivity)
      _ ≤ c^2*ε^2*1*((1+J)*I) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ' (by positivity)) (by positivity)
      _ = _ := by ring
  have hte : ε ∈ Icc (0:ℝ) 1 := ⟨he.1.le,he.2⟩
  have gK := signed_group_integrable hh hte hK
  have gR := signed_group_integrable hh hte hRint
  have gW := signed_group_integrable hh hte hωsq
  unfold signedSecondCoeff
  simp_rw [heq]
  have hf : Integrable (fun z => K z^2-(2*c*ε*β)*R z) (SignedGroupLaw ε h) :=
    gK.sub (gR.const_mul _)
  rw [integral_add hf (gW.const_mul _),integral_sub gK (gR.const_mul _),integral_const_mul,
    integral_const_mul]
  linarith only [hKact,hx,hy]

end
end V8.RealModel
