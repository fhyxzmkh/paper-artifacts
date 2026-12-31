import V8Math.BandOrigin
import V8Math.SumDensity
import V8Math.LikelihoodLift
import V8Math.SignedMoments
import V8Math.PilotGood

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel
noncomputable section

abbrev SignedGroupLaw (ε : ℝ) (h : ℝ → ℝ) := Measure.pi (fun _ : Fin 4 => shapeLaw ε h)

theorem signed_shapeWeight_lp {ε : ℝ} {h : ℝ → ℝ} (hh : BandShape h) :
    MemLp (shapeWeight ε h) 2 standardG := by
  obtain ⟨C,_,hC⟩ := hh.weightBound ε
  exact MemLp.of_bound (hh.weightMeas ε).aestronglyMeasurable C
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)

theorem signed_shapeWeight_mass {ε : ℝ} {h : ℝ → ℝ} (hh : BandShape h) :
    (∫ x, shapeWeight ε h x ∂standardG) = 1 := by
  unfold shapeWeight
  rw [integral_add (integrable_const _) (hh.int.const_mul _),
    integral_const_mul,hh.zero,integral_const,probReal_univ,one_smul,mul_zero,add_zero]

theorem signed_shapeWeight_second {ε : ℝ} {h : ℝ → ℝ} (hh : BandShape h) :
    (∫ x, shapeWeight ε h x ^ 2 ∂standardG) ≤ 1+ε^2 := by
  have hi : MemLp h 2 standardG := by
    apply MemLp.of_bound hh.meas.aestronglyMeasurable 1
    exact ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hh.bound x
  have hbound : (∫ x, h x^2 ∂standardG) ≤ 1 := by
    have hp (x) : h x^2 ≤ 1 := by
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hh.bound x) 2
    simpa using integral_mono hi.integrable_sq (integrable_const (1:ℝ)) hp
  have he := gaussian_square_mix (memLp_const (1:ℝ)) hi 1 ε
  simp only [one_mul,one_pow,integral_const,probReal_univ,one_smul,hh.zero,mul_zero,add_zero] at he
  unfold shapeWeight
  rw [he]
  exact add_le_add le_rfl (mul_le_of_le_one_right (sq_nonneg ε) hbound)

theorem signed_group_density {ε : ℝ} {h : ℝ → ℝ} (hh : BandShape h)
    (he : ε ∈ Icc (0:ℝ) 1) :
    SignedGroupLaw ε h = (gaussianRows (Fin 4)).withDensity
      (fun y => ENNReal.ofReal (tensorTerm 4 (shapeWeight ε h) y)) := by
  let _ := hh.prob he
  exact iid_density (A := shapeLaw ε h) 4 (signed_shapeWeight_lp (ε := ε) hh) (hh.nonneg he) rfl

theorem signed_group_integral {ε : ℝ} {h : ℝ → ℝ} (hh : BandShape h)
    (he : ε ∈ Icc (0:ℝ) 1) (f : (Fin 4 → ℝ) → ℝ) :
    (∫ y, f y ∂SignedGroupLaw ε h) =
      ∫ y, f y*tensorTerm 4 (shapeWeight ε h) y ∂gaussianRows (Fin 4) := by
  have hm : Measurable (tensorTerm 4 (shapeWeight ε h)) :=
    Finset.measurable_prod _ (fun i _ => (hh.weightMeas ε).comp (measurable_pi_apply i))
  rw [signed_group_density hh he,integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    have hnn : 0 ≤ tensorTerm 4 (shapeWeight ε h) y := Finset.prod_nonneg fun _ _ => hh.nonneg he _
    dsimp only
    rw [ENNReal.toReal_ofReal hnn,smul_eq_mul,mul_comm]

theorem signed_group_likelihood_chi {ε : ℝ} {h : ℝ → ℝ} (hh : BandShape h) :
    (∫ y, (tensorTerm 4 (shapeWeight ε h) y-1)^2 ∂gaussianRows (Fin 4)) ≤ (1+ε^2)^4-1 := by
  have hm : (∫ y, tensorTerm 4 (shapeWeight ε h) y ∂gaussianRows (Fin 4)) = 1 := by
    unfold tensorTerm gaussianRows
    rw [integral_fintype_prod_eq_pow,Fintype.card_fin,signed_shapeWeight_mass hh,one_pow]
  rw [likelihood_centered (tensorTerm_lp 4 (signed_shapeWeight_lp hh)) hm,tensorTerm_square]
  exact sub_le_sub (pow_le_pow_left₀ (integral_nonneg fun _ => sq_nonneg _) (signed_shapeWeight_second hh) 4)
    le_rfl

theorem signed_group_bound_mean {ε : ℝ} {h : ℝ → ℝ} (hh : BandShape h)
    (he : ε ∈ Icc (0:ℝ) 1) {f : (Fin 4 → ℝ) → ℝ}
    (hf : MemLp f 2 (gaussianRows (Fin 4))) (hz : (∫ y, f y ∂gaussianRows (Fin 4)) = 0) :
    |∫ y, f y ∂SignedGroupLaw ε h| ≤
      √(∫ y, f y^2 ∂gaussianRows (Fin 4)) * √((1+ε^2)^4-1) := by
  let L := tensorTerm 4 (shapeWeight ε h)
  have hi : MemLp L 2 (gaussianRows (Fin 4)) := tensorTerm_lp 4 (signed_shapeWeight_lp hh)
  rw [signed_group_integral hh he]
  have eq : (∫ y, f y*(L y-1) ∂gaussianRows (Fin 4)) =
      ∫ y, f y*L y ∂gaussianRows (Fin 4) := by
    simp_rw [mul_sub,mul_one]
    have hfL : Integrable (fun y => f y*L y) (gaussianRows (Fin 4)) := hf.integrable_mul hi
    rw [integral_sub hfL (hf.integrable (by norm_num)),hz,sub_zero]
  rw [← eq]
  refine (integral_cauchy hf (hi.sub (memLp_const 1))).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (signed_group_likelihood_chi hh)) (Real.sqrt_nonneg _)

theorem signed_group_expect_nonneg {ε : ℝ} {h : ℝ → ℝ} (hh : BandShape h)
    (he : ε ∈ Icc (0:ℝ) 1) {f : (Fin 4 → ℝ) → ℝ}
    (hf : Integrable f (gaussianRows (Fin 4))) (hfn : ∀ y, 0 ≤ f y) :
    (1-ε)^4*(∫ y, f y ∂gaussianRows (Fin 4)) ≤ (∫ y, f y ∂SignedGroupLaw ε h) ∧
      (∫ y, f y ∂SignedGroupLaw ε h) ≤ (1+ε)^4*(∫ y, f y ∂gaussianRows (Fin 4)) := by
  have hprod (y : Fin 4 → ℝ) : tensorTerm 4 (shapeWeight ε h) y ∈ Icc ((1-ε)^4) ((1+ε)^4) := by
    constructor
    · unfold tensorTerm
      simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
        (Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin 4 => 1-ε)
          (g := fun i => shapeWeight ε h (y i)) (fun _ _ => sub_nonneg.mpr he.2)
          (fun i _ => (hh.range he.1 (y i)).1))
    · unfold tensorTerm
      simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
        (Finset.prod_le_prod₀ (s := Finset.univ) (g := fun _ : Fin 4 => 1+ε)
          (fun i _ => hh.nonneg he (y i)) (fun i _ => (hh.range he.1 (y i)).2))
  have hm : Measurable (tensorTerm 4 (shapeWeight ε h)) :=
    Finset.measurable_prod _ (fun i _ => (hh.weightMeas ε).comp (measurable_pi_apply i))
  have hB : UniformBound (tensorTerm 4 (shapeWeight ε h)) :=
    ⟨(1+ε)^4,pow_nonneg (by linarith [he.1]) 4,fun y => by
      rw [abs_of_nonneg ((pow_nonneg (sub_nonneg.mpr he.2) 4).trans (hprod y).1)]
      exact (hprod y).2⟩
  have hi := hB.mul_integrable hm hf
  rw [signed_group_integral hh he,← integral_const_mul,← integral_const_mul]
  constructor
  · exact integral_mono (hf.const_mul _) hi
      (fun y => by simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hprod y).1 (hfn y))
  · exact integral_mono hi (hf.const_mul _)
      (fun y => by simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hprod y).2 (hfn y))

theorem signed_unit_read_reference {a : Fin 4 → ℝ} (ha : ∑ i, a i^2 = 1) :
    MeasurePreserving (rowRead a) (gaussianRows (Fin 4)) standardG := by
  have hA : OrthoRows (fun _ : Unit => a) := by
    intro j k
    simpa only [Subsingleton.elim j k,ite_true,sq] using ha
  exact (measurePreserving_eval (fun _ : Unit => standardG) ()).comp (gaussianRows_preserving hA)

theorem signed_group_weight_bounds {a : Fin 4 → ℝ} (ha : ∑ i, a i^2 = 1)
    {d p : ℝ} (hp : p ∈ Icc (0:ℝ) (1/2)) (hI : signedWeightVariance d p ≤ 0.19405)
    {ε : ℝ} {h : ℝ → ℝ} (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 0.015) :
    let ω := fun x => signedWeight d p (rowRead a x)
    |∫ x, ω x ∂SignedGroupLaw ε h| ≤ 0.014 ∧
      (∫ x, ω x^2 ∂SignedGroupLaw ε h) ≤ 0.21 ∧
      (1-ε)^4*signedWeightVariance d p ≤ (∫ x, ω x^2 ∂SignedGroupLaw ε h) := by
  intro ω
  have hP := signed_unit_read_reference ha
  have hf : MemLp ω 2 (gaussianRows (Fin 4)) := by
    apply MemLp.of_bound ((signedWeight_meas d p).comp hP.measurable).aestronglyMeasurable
      (capBiasUnit*√d)
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      exact signedWeight_bound ⟨hp.1,hp.2.trans (by norm_num)⟩ _
  have hz : (∫ x, ω x ∂gaussianRows (Fin 4)) = 0 := by
    have hm := integral_map hP.aemeasurable (signedWeight_meas d p).aestronglyMeasurable
    rw [hP.map_eq,signed_weight_mean d hp] at hm
    exact hm.symm
  have hv : (∫ x, ω x^2 ∂gaussianRows (Fin 4)) = signedWeightVariance d p := by
    have hm := integral_map hP.aemeasurable ((signedWeight_meas d p).pow_const (2:ℕ)).aestronglyMeasurable
    rw [hP.map_eq,signed_weight_second d hp] at hm
    exact hm.symm
  have hpin : ε ∈ Icc (0:ℝ) 1 := ⟨he.1, he.2.trans (by norm_num)⟩
  have hm := signed_group_bound_mean hh hpin hf hz
  have hi := signed_group_expect_nonneg hh hpin hf.integrable_sq (fun _ => sq_nonneg _)
  rw [hv] at hm hi
  have et := pow_le_pow_left₀ he.1 he.2 2
  have hpw : (1+ε^2)^4-1 ≤ (1+(0.015:ℝ)^2)^4-1 :=
    sub_le_sub (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl et) 4) le_rfl
  constructor
  · refine hm.trans ((mul_le_mul (Real.sqrt_le_sqrt hI) (Real.sqrt_le_sqrt hpw)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ?_)
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 0.19405),Real.sq_sqrt (by norm_num)]
    norm_num
  · refine ⟨hi.2.trans ?_,hi.1⟩
    have hl : signedWeightVariance d p ≥ 0 := by rw [← hv]; exact integral_nonneg fun _ => sq_nonneg _
    have hε : (1+ε)^4 ≤ (1+(0.015:ℝ))^4 := pow_le_pow_left₀ (by linarith [he.1])
      (by linarith [he.2]) 4
    exact (mul_le_mul hε hI hl (by norm_num)).trans (by norm_num)

theorem signed_group_adaptive_weight_lower {ε : ℝ} {h : ℝ → ℝ} (hh : BandShape h)
    (he : ε ∈ Icc (0:ℝ) 0.015) :
    0.182 < ∫ x, signedWeight 2 0.497 (rowRead signedContrast4 x)^2 ∂SignedGroupLaw ε h := by
  have hp : (0.497:ℝ) ∈ Icc 0 (1/2) := by constructor <;> norm_num
  have hl := (signed_group_weight_bounds signedContrast4_unit hp signed_weight_two_interval.2.le hh he).2.2
  apply lt_of_lt_of_le _ hl
  calc
    _ < (1-(0.015:ℝ))^4*0.19404 := by norm_num
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by norm_num) (sub_le_sub_left he.2 1) 4)
      signed_weight_two_interval.1.le (by norm_num) (by positivity)

end
end V8.RealModel


