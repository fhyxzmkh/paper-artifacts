import V8Math.LiftDegree
import V8Math.GeometricTail

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] {B : κ → Option ι → ℝ}
  {L : (κ → ℝ) → ℝ} {t : ℝ}

theorem liftDegree_pad (ho : OrthoRows B) (t : ℝ) :
    liftDegree ho t (Fintype.card ι+1) = 0 := by
  have hi : degreeVector ι t (Fintype.card ι+1) = 0 := by
    apply Lp.ext
    filter_upwards [(inputDegree_lp (ι := ι) t (Fintype.card ι+1)).coeFn_toLp,
      Lp.coeFn_zero ℂ 2 (gaussianRows (Option ι))] with y hy hz
    refine hy.trans (Eq.trans ?_ hz.symm)
    simp [inputDegree,Finset.powersetCard_eq_empty.mpr
      (by simp : (Finset.univ : Finset ι).card < Fintype.card ι+1)]
  rw [liftDegree,hi,map_zero]

theorem likelihoodLift_padded (ho : OrthoRows B) (t : ℝ) (ζ : ℂ) :
    vectorPolynomial (Finset.range (Fintype.card ι+2)) (liftDegree ho t) ζ =
      likelihoodLift ho t ζ := by
  rw [vectorPolynomial,Finset.sum_range_succ,liftDegree_pad,smul_zero,add_zero,
    likelihoodLift_expansion]

theorem liftDegree_energy (ho : OrthoRows B)
    (hl : ∀ i, leverage B (some i) ≤ 1/2) (hr : reportTrace B ≤ 19)
    (ht : 0 < |t|) (he : |t| ≤ 0.01) :
    (∑ j ∈ Finset.Ico 1 (Fintype.card ι+2),
      (0.35/|t|)^(2*j)*‖liftDegree ho t j‖^2) ≤ (1+0.138^2:ℝ)^19-1 := by
  have hh := vector_circle_bound (Finset.range (Fintype.card ι+2)) (liftDegree ho t)
    (by positivity : 0 ≤ 0.35/|t|) (A := (1+0.138^2:ℝ)^19)
    (fun z hz => by rw [likelihoodLift_padded];exact likelihoodLift_circle ho hl hr ht he hz)
  rw [Finset.range_eq_Ico,Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < Fintype.card ι+2),
    mul_zero,pow_zero,one_mul,liftDegree_zero_norm] at hh
  exact le_sub_iff_add_le.mpr ((add_comm _ _).trans_le hh)

def liftTail (ho : OrthoRows B) (t : ℝ) :=
  ∑ j ∈ Finset.Ico 2 (Fintype.card ι+2), liftDegree ho t j

theorem liftTail_sq (ho : OrthoRows B)
    (hl : ∀ i, leverage B (some i) ≤ 1/2) (hr : reportTrace B ≤ 19)
    (ht : 0 < |t|) (he : |t| ≤ 0.01) :
    ‖liftTail ho t‖^2 ≤ ((1+0.138^2:ℝ)^19-1) /
      ((0.35/|t|)^2*((0.35/|t|)^2-1)) := by
  have h := liftDegree_energy ho hl hr ht he
  have hR : 1 < 0.35/|t| := (lt_div_iff₀ ht).mpr (by linarith)
  refine (circle_coefficient_tail (liftDegree ho t) hR (by omega : 2 ≤ Fintype.card ι+2)).trans ?_
  have h1 : 0 ≤ (0.35/|t|)^2-1 := by nlinarith
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < Fintype.card ι+2)] at h
  exact (le_add_of_nonneg_left (by positivity)).trans h

theorem liftTail_eq (ho : OrthoRows B) (t : ℝ) :
    liftTail ho t = likelihoodLift ho t 1 - liftDegree ho t 0 - liftDegree ho t 1 := by
  rw [← likelihoodLift_padded,vectorPolynomial,Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < Fintype.card ι+2),
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < Fintype.card ι+2)]
  simp only [one_pow,one_smul,Nat.reduceAdd,liftTail]
  abel

end
end V8.RealModel
