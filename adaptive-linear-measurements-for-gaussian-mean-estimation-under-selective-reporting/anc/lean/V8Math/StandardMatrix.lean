import V8Math.GaussianRN

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open InformationTheory

variable {I : Type} [Fintype I] {n : ℕ} {B : Fin n → I → ℝ}
    {q : I → Measure ℝ} [∀ i, IsProbabilityMeasure (q i)]

theorem gaussian_pi_expect (hk : ∀ i, klDiv (q i) standardG ≠ ⊤)
    (z : (I → ℝ) → ℝ) :
    (∫ x, z x ∂Measure.pi q) =
    ∫ x, independentWeight (fun i => gaussianRN (q i)) x*z x ∂gaussianRows I := by
  have mf := independentWeight_meas (fun i => gaussianRN_meas (q i))
  rw [gaussianRN_pi hk,integral_withDensity_eq_integral_toReal_smul mf.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (independentWeight_nonneg (fun i => gaussianRN_weight (hk i)) _),
    smul_eq_mul]

theorem standardMatrix_ac (ho : OrthoRows B) (hk : ∀ i, klDiv (q i) standardG ≠ ⊤) :
    (Measure.pi q).map (observeRows B) ≪ gaussianRows (Fin n) := by
  have ha : Measure.pi q ≪ gaussianRows I := by
    rw [gaussianRN_pi hk]
    exact withDensity_absolutelyContinuous _ _
  have he := ha.map (observeRows_meas B)
  rw [(gaussianRows_preserving ho).map_eq] at he
  exact he

theorem standardMatrix_kl (ho : OrthoRows B) (hk : ∀ i, klDiv (q i) standardG ≠ ⊤) :
    klDiv ((Measure.pi q).map (observeRows B)) (gaussianRows (Fin n)) ≤
      ENNReal.ofReal ((∑ i, leverage B i * (klDiv (q i) standardG).toReal) +
        (∑ i, (∫ x, x ∂q i)^2)/2) := by
  let _ : IsProbabilityMeasure ((Measure.pi q).map (observeRows B)) :=
    (Measure.isProbabilityMeasure_map_iff (observeRows_meas B).aemeasurable).mpr inferInstance
  apply kl_le_of_bounded_tests (standardMatrix_ac ho hk)
  intro z mz bz
  have ht := testComparison ho (f := fun i => gaussianRN (q i))
    (fun i => gaussianRN_weight (hk i)) (fun i => gaussianRN_one (klDiv_ne_top_iff.mp (hk i)).1)
    z mz bz
  simp only [fun i => gaussianRN_ent (klDiv_ne_top_iff.mp (hk i)).1,
    fun i => gaussianRN_first (klDiv_ne_top_iff.mp (hk i)).1] at ht
  rw [integral_map (observeRows_meas B).aemeasurable mz.aestronglyMeasurable,
    gaussian_pi_expect hk (fun x => z (observeRows B x))]
  exact ht

theorem standardMatrix (ho : OrthoRows B) (hk : ∀ i, klDiv (q i) standardG ≠ ⊤)
    (hz : ∀ i, (∫ x, x ∂q i) = 0) :
    klDiv ((Measure.pi q).map (observeRows B)) (gaussianRows (Fin n)) ≤
      ∑ i, ENNReal.ofReal (leverage B i)*klDiv (q i) standardG := by
  have h := standardMatrix_kl ho hk
  simp only [hz,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,zero_div,add_zero] at h
  refine h.trans_eq ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    mul_nonneg (leverage_nonneg _ _) ENNReal.toReal_nonneg)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [ENNReal.ofReal_mul (leverage_nonneg B i),ENNReal.ofReal_toReal (hk i)]

end
end V8.RealModel
