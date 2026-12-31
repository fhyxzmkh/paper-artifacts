import Readout12.Setup
import V8Math.PilotGood
import V8Math.ConditionalSquare

open MeasureTheory ProbabilityTheory Real Set
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace V8.RealModel.Readout12
noncomputable section

/-- Integrating the conditional good-sample bound keeps the ideal risk and a single
    Cauchy–Schwarz cross term. Bad samples pay the clipped loss bound of four. -/
theorem integrate_good_mse {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure X} {Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {L : Y × X → ℝ} {D : X → ℝ} {G : Set X}
    (mL : Measurable L) (mD : Measurable D) (mG : MeasurableSet G)
    (hL : ∀ z, L z ∈ Icc (0 : ℝ) 4) (hD : Integrable (fun x => D x^2) P)
    (hIdeal : (∫ x, D x^2 ∂P) ≤ idealBound)
    (hBad : P.real Gᶜ ≤ badBound)
    (hGood : ∀ x ∈ G, (∫ y, L (y,x) ∂Q) ≤
      D x^2 + 2 * |D x| * biasBound + addedVariance + biasBound^2) :
    (∫ z, L z ∂Q.prod P) ≤
      idealBound + 2 * √idealBound * biasBound + addedVariance + biasBound^2 + 4 * badBound := by
  have hB : 0 ≤ biasBound := by norm_num [biasBound, contrastVariance, contrastHalfRange]
  have hV : 0 ≤ addedVariance := by
    norm_num [addedVariance, smallVariance, smallHalfRange, contrastVariance, contrastHalfRange, groupCount]
  have lpD : MemLp D 2 P := (memLp_two_iff_integrable_sq mD.aestronglyMeasurable).mpr hD
  have iDabs : Integrable (fun x => |D x|) P := (lpD.integrable one_le_two).abs
  have habs : (∫ x, |D x| ∂P) ≤ √idealBound := by
    have hh := integral_cauchy (f := fun x => |D x|) (g := fun _ => (1 : ℝ))
      (by simpa only [Real.norm_eq_abs] using lpD.norm) (memLp_const (1 : ℝ))
    have hnonneg : 0 ≤ ∫ x, |D x| ∂P := integral_nonneg (fun _ => abs_nonneg _)
    have hc : (∫ x, |D x| ∂P) ≤ √(∫ x, D x^2 ∂P) := by
      simpa only [mul_one, abs_of_nonneg hnonneg, sq_abs, one_pow, integral_const,
        probReal_univ, one_smul, Real.sqrt_one] using hh
    exact hc.trans (Real.sqrt_le_sqrt hIdeal)
  let H := fun x => D x^2 + 2 * |D x| * biasBound + addedVariance + biasBound^2
  have iH : Integrable H P := by
    unfold H
    have imul : Integrable (fun x => 2 * |D x| * biasBound) P :=
      (iDabs.const_mul 2).mul_const _
    exact ((hD.add imul).add (integrable_const _)).add (integrable_const _)
  have hH : ∀ x, 0 ≤ H x := by
    intro x
    unfold H
    positivity
  have iL : Integrable L (Q.prod P) :=
    (integrable_const (4 : ℝ)).mono' mL.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (hL z).1]
      exact (hL z).2)
  let K := fun x => ∫ y, L (y,x) ∂Q
  have iK : Integrable K P := iL.integral_prod_right
  have hK : ∀ x, K x ≤ 4 := by
    intro x
    have m : Measurable (fun y => L (y,x)) := mL.comp (measurable_id.prodMk measurable_const)
    have h : Integrable (fun y => L (y,x)) Q :=
      (integrable_const (4 : ℝ)).mono' m.aestronglyMeasurable (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (hL (y,x)).1]
        exact (hL (y,x)).2)
    have h' := integral_mono h (integrable_const (4 : ℝ)) (fun y => (hL (y,x)).2)
    simpa only [K, integral_const, probReal_univ, one_smul] using h'
  have hg : (∫ x in G, K x ∂P) ≤ ∫ x, H x ∂P :=
    (setIntegral_mono_on iK.integrableOn iH.integrableOn mG hGood).trans
      (setIntegral_le_integral iH (ae_of_all _ hH))
  have hb : (∫ x in Gᶜ, K x ∂P) ≤ 4 * badBound := by
    have hd := setIntegral_mono_on iK.integrableOn (integrable_const (4 : ℝ)) mG.compl
      (fun x _ => hK x)
    rw [setIntegral_const, smul_eq_mul] at hd
    exact hd.trans ((mul_le_mul_of_nonneg_right hBad (by norm_num : (0 : ℝ) ≤ 4)).trans_eq
      (mul_comm badBound 4))
  have hm : (∫ x, H x ∂P) ≤
      idealBound + 2 * √idealBound * biasBound + addedVariance + biasBound^2 := by
    let J := fun x => 2 * |D x| * biasBound
    have ij : Integrable J P := (iDabs.const_mul 2).mul_const _
    change (∫ x, D x^2 + J x + addedVariance + biasBound^2 ∂P) ≤ _
    have iDJ : Integrable (fun x => D x^2 + J x) P := hD.add ij
    have iA : Integrable (fun x => D x^2 + J x + addedVariance) P :=
      iDJ.add (integrable_const addedVariance)
    rw [integral_add iA (integrable_const (biasBound^2)),
      integral_add iDJ (integrable_const addedVariance), integral_add hD ij]
    simp only [J, integral_mul_const, integral_const_mul, integral_const, probReal_univ, one_smul]
    have hcross := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs (by norm_num : (0:ℝ) ≤ 2)) hB
    linarith only [hIdeal, hcross]
  rw [integral_prod_symm _ iL]
  change (∫ x, K x ∂P) ≤ _
  rw [← integral_add_compl mG iK]
  exact add_le_add (hg.trans hm) hb

end
end V8.RealModel.Readout12
