import V8Math.DropVariance
import V8Math.SignedProtocol

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel
noncomputable section

def signedWeightVariance (d p : ℝ) := (capBiasUnit*√d)^2 * dropMean p

theorem signed_weight_scoreDrop (d : ℝ) {p : ℝ} (hp : 0 ≤ p) (x : ℝ) :
    signedWeight d p x = capBiasUnit*√d*scoreDrop p (√p*x) := by
  rw [signedWeight,scoreDrop,scoreKernel,mul_pow,Real.sq_sqrt hp]
  congr 2
  rw [show -(p*x^2) = -p*x^2 by ring]
  ring

theorem signed_weight_mean (d : ℝ) {p : ℝ} (hp : p ∈ Icc (0:ℝ) (1/2)) :
    (∫ x, signedWeight d p x ∂standardG) = 0 := by
  have mk : Measurable (fun x : ℝ => scoreKernel p (√p*x)) :=
    (scoreKernel_cont p).measurable.comp (measurable_id.const_mul _)
  have hk : Integrable (fun x : ℝ => scoreKernel p (√p*x)) standardG := by
    refine Integrable.of_bound mk.aestronglyMeasurable 2 (ae_of_all _ fun x => ?_)
    obtain ⟨h0,h1⟩ := scoreKernel_bound hp.2 (√p*x)
    rwa [Real.norm_of_nonneg h0]
  simp_rw [signed_weight_scoreDrop d hp.1]
  rw [integral_const_mul]
  unfold scoreDrop
  rw [integral_sub (integrable_const _) hk,integral_const,probReal_univ,one_smul,
    scoreKernel_mean hp,sub_self,mul_zero]

theorem signed_weight_second (d : ℝ) {p : ℝ} (hp : p ∈ Icc (0:ℝ) (1/2)) :
    (∫ x, signedWeight d p x^2 ∂standardG) = signedWeightVariance d p := by
  simp_rw [signed_weight_scoreDrop d hp.1,mul_pow]
  rw [integral_const_mul,← mul_pow]
  exact congrArg (fun v => (capBiasUnit*√d)^2*v) (scoreDrop_second hp)

theorem signed_weight_variance_formula {d : ℝ} (hd : 0 ≤ d) (p : ℝ) :
    signedWeightVariance d p = (2*d/π)*(1/√(1-p^2)-1) := by
  rw [signedWeightVariance,mul_pow,Real.sq_sqrt hd,dropMean,capBiasUnit,
    Real.sq_sqrt (by positivity)]
  ring

theorem signed_weight_variance_interval {d p qlo qhi a b : ℝ}
    (hd : 0 ≤ d) (hqlo : 0 < qlo) (hqhi0 : 0 ≤ qhi) (hqhi : qhi ≤ 1)
    (hroot₁ : qlo^2 ≤ 1-p^2) (hroot₂ : 1-p^2 ≤ qhi^2)
    (ha : a < (2*d/3.14159266)*(1/qhi-1))
    (hb : (2*d/3.14159265)*(1/qlo-1) < b) :
    a < signedWeightVariance d p ∧ signedWeightVariance d p < b := by
  rw [signed_weight_variance_formula hd]
  have hrlo : qlo ≤ √(1-p^2) := Real.le_sqrt_of_sq_le hroot₁
  have hrhi : √(1-p^2) ≤ qhi := Real.sqrt_le_iff.mpr ⟨hqhi0,hroot₂⟩
  have hroot := hqlo.trans_le hrlo
  have hqh := hroot.trans_le hrhi
  have hlo := sub_le_sub_right (one_div_le_one_div_of_le hroot hrhi) 1
  have hhi := sub_le_sub_right (one_div_le_one_div_of_le hqlo hrlo) 1
  have hπlo : (2*d)/3.14159266 ≤ (2*d)/π :=
    div_le_div_of_nonneg_left (by positivity) pi_pos (by linarith only [Real.pi_lt_d20])
  have hπhi : (2*d)/π ≤ (2*d)/3.14159265 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [Real.pi_gt_d20])
  have hnn : 0 ≤ 1/qhi-1 := sub_nonneg.mpr ((le_div_iff₀ hqh).mpr (by linarith))
  have hnn' : 0 ≤ 1/√(1-p^2)-1 := hnn.trans hlo
  exact ⟨ha.trans_le (mul_le_mul hπlo hlo hnn (by positivity)),
    (mul_le_mul hπhi hhi hnn' (by positivity)).trans_lt hb⟩

theorem signed_weight_two_interval :
    0.19404 < signedWeightVariance 2 0.497 ∧ signedWeightVariance 2 0.497 < 0.19405 := by
  exact signed_weight_variance_interval (qlo := 0.86775054) (qhi := 0.86775055)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem signed_weight_four_interval :
    0.08351 < signedWeightVariance 4 0.25 ∧ signedWeightVariance 4 0.25 < 0.08352 := by
  exact signed_weight_variance_interval (qlo := 0.96824583) (qhi := 0.96824584)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def signedPairRows (j : Fin 2) : Fin 4 → ℝ := ![signedContrast4,signedTotal2] j

theorem signed_pair_ortho : OrthoRows signedPairRows := by
  intro j k
  fin_cases j <;> fin_cases k
  · simpa [signedPairRows,←sq] using signedContrast4_unit
  · simpa [signedPairRows] using signedContrast4_perp
  · simpa [signedPairRows,mul_comm] using signedContrast4_perp
  · simpa [signedPairRows,←sq] using signedTotal2_unit

theorem signed_pair_reference :
    MeasurePreserving (observeRows signedPairRows) (gaussianRows (Fin 4)) (gaussianRows (Fin 2)) :=
  gaussianRows_preserving signed_pair_ortho

end
end V8.RealModel


