import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

set_option autoImplicit false

namespace Paper

private noncomputable def unitGaussianLikelihoodRatio (m n x : ℝ) : ℝ :=
  Real.exp ((n-m)*x + (m^2-n^2)/2)

private theorem unitGaussianLikelihoodRatio_measurable (m n : ℝ) :
    Measurable (unitGaussianLikelihoodRatio m n) := by unfold unitGaussianLikelihoodRatio; fun_prop

private theorem unitGaussian_weightedPDF (m n x : ℝ) :
    gaussianPDFReal m 1 x * unitGaussianLikelihoodRatio m n x = gaussianPDFReal n 1 x := by
  simp only [gaussianPDFReal_def, unitGaussianLikelihoodRatio]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  norm_num
  ring

private theorem unitGaussian_withDensity_ratio (m n : ℝ) :
    (gaussianReal m 1).withDensity (fun x => ENNReal.ofReal (unitGaussianLikelihoodRatio m n x)) =
      gaussianReal n 1 := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero]
  have hG : Measurable (fun x => ENNReal.ofReal (unitGaussianLikelihoodRatio m n x)) :=
    ENNReal.measurable_ofReal.comp (unitGaussianLikelihoodRatio_measurable m n)
  rw [← withDensity_mul volume (f := gaussianPDF m 1) (measurable_gaussianPDF m 1) hG]
  congr 1
  funext x
  simp only [Pi.mul_apply, gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), unitGaussian_weightedPDF]

private theorem unitGaussianLikelihoodRatio_pow_eq (j : ℕ) (m n x : ℝ) :
    (unitGaussianLikelihoodRatio m n x)^j =
      Real.exp ((j : ℝ)*((m^2-n^2)/2)) * Real.exp (((j : ℝ)*(n-m))*x) := by
  rw [unitGaussianLikelihoodRatio, ← Real.exp_natCast_mul, ← Real.exp_add]
  congr 1
  ring

private theorem unitGaussianLikelihoodRatio_pow_integrable (j : ℕ) (m n : ℝ) :
    Integrable (fun x => (unitGaussianLikelihoodRatio m n x)^j) (gaussianReal m 1) := by
  simp_rw [unitGaussianLikelihoodRatio_pow_eq]
  exact (integrable_exp_mul_gaussianReal ((j : ℝ)*(n-m))).const_mul _

private theorem integral_unitGaussianLikelihoodRatio_pow (j : ℕ) (m n : ℝ) :
    (∫ x, (unitGaussianLikelihoodRatio m n x)^j ∂gaussianReal m 1) =
      Real.exp ((j : ℝ)*((j : ℝ)-1)*(n-m)^2/2) := by
  have hM (t : ℝ) : (∫ x, Real.exp (t*x) ∂gaussianReal m 1) = Real.exp (m*t+t^2/2) := by
    change mgf id (gaussianReal m 1) t = _
    rw [mgf_id_gaussianReal]
    simp
  simp_rw [unitGaussianLikelihoodRatio_pow_eq]
  rw [integral_const_mul, hM, ← Real.exp_add]
  congr 1
  ring

theorem abs_integral_unitGaussian_mean_sub_le (m n : ℝ) {M : ℝ} (hM : 0 ≤ M)
    {loss : ℝ→ℝ} (hMeas : Measurable loss) (hLoss : ∀ x, 0 ≤ loss x ∧ loss x ≤ M) :
    |(∫ x, loss x ∂gaussianReal n 1) - ∫ x, loss x ∂gaussianReal m 1| ≤
      M * Real.sqrt (Real.exp ((n-m)^2) - 1) := by
  let P := gaussianReal m 1
  let L := unitGaussianLikelihoodRatio m n
  let C := Real.exp ((n-m)^2) - 1
  let B := Real.sqrt C
  have hC : 0 ≤ C := sub_nonneg.2 (Real.one_le_exp_iff.2 (sq_nonneg _))
  have hB₂ : B^2 = C := Real.sq_sqrt hC
  have hLmeas : Measurable L := unitGaussianLikelihoodRatio_measurable m n
  have hLInt : Integrable L P := by simpa only [pow_one] using unitGaussianLikelihoodRatio_pow_integrable 1 m n
  have hLSqInt : Integrable (fun x => (L x)^2) P := unitGaussianLikelihoodRatio_pow_integrable 2 m n
  have hE₁ : (∫ x, L x ∂P) = 1 := by
    have h := integral_unitGaussianLikelihoodRatio_pow 1 m n
    norm_num at h
    exact h
  have hE₂ : (∫ x, (L x)^2 ∂P) = Real.exp ((n-m)^2) := by
    have h := integral_unitGaussianLikelihoodRatio_pow 2 m n
    norm_num at h
    exact h
  have hErr : Integrable (fun x => L x - 1) P := hLInt.sub (integrable_const _)
  have hAbs : Integrable (fun x => |L x - 1|) P := hErr.abs
  have hSq : Integrable (fun x => (L x-1)^2) P := by
    have he : (fun x => (L x-1)^2) = ((fun x => (L x)^2) - (fun x => 2*L x)) + (fun _ => 1) := by
      funext x
      simp only [Pi.sub_apply, Pi.add_apply]
      ring
    rw [he]
    exact (hLSqInt.sub (hLInt.const_mul _)).add (integrable_const _)
  have hCeq : (∫ x, (L x-1)^2 ∂P) = C := by
    let F (x : ℝ) := (L x)^2-2*L x
    have hF : Integrable F P := hLSqInt.sub (hLInt.const_mul 2)
    have he : (fun x => (L x-1)^2) = fun x => F x + 1 := by funext x; unfold F; ring
    have hFSum : (∫ x, F x ∂P) = (∫ x, (L x)^2 ∂P) - ∫ x, 2*L x ∂P :=
      integral_sub hLSqInt (hLInt.const_mul 2)
    rw [he, integral_add hF (integrable_const (1 : ℝ)), hFSum, integral_const_mul, hE₁, hE₂]
    simp [C, P]
    ring
  have hAbsBound : (∫ x, |L x-1| ∂P) ≤ B := by
    by_cases hB : 0 < B
    · have hY (x) : (2*B)*|L x-1| ≤ (L x-1)^2+B^2 := by
        nlinarith only [sq_nonneg (|L x-1|-B), sq_abs (L x-1)]
      have hI := integral_mono (hAbs.const_mul (2*B)) (hSq.add (integrable_const (B^2))) hY
      change (∫ x, (2*B)*|L x-1| ∂P) ≤ ∫ x, (L x-1)^2 + B^2 ∂P at hI
      rw [integral_const_mul, integral_add hSq (integrable_const (B^2)), hCeq, integral_const] at hI
      simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hI
      apply (mul_le_mul_iff_of_pos_left (show 0 < 2*B by positivity)).1
      nlinarith only [hI, hB₂]
    · have hB₀ : B = 0 := le_antisymm (le_of_not_gt hB) (Real.sqrt_nonneg _)
      have hC₀ : C = 0 := by rw [← hB₂,hB₀,zero_pow]; norm_num
      have he : Real.exp ((n-m)^2) = 1 := sub_eq_zero.mp hC₀
      have hδ₂ : (n-m)^2 = 0 := Real.exp_injective (he.trans Real.exp_zero.symm)
      have hδ : (n-m)*(n-m) = 0 := by simpa only [pow_two] using hδ₂
      have hn : n = m := sub_eq_zero.mp (mul_self_eq_zero.1 hδ)
      subst n
      simp [L, unitGaussianLikelihoodRatio, hB₀]
  have hBase : Integrable loss P := by
    refine Integrable.of_bound hMeas.aestronglyMeasurable M (Eventually.of_forall fun x => ?_)
    simpa [Real.norm_eq_abs, abs_of_nonneg (hLoss x).1] using (hLoss x).2
  have hWt : Integrable (fun x => L x * loss x) P := by
    refine (hLInt.const_mul M).mono' (hLmeas.mul hMeas).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      have hl : 0 ≤ L x := Real.exp_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hl (hLoss x).1), mul_comm M]
      exact mul_le_mul_of_nonneg_left (hLoss x).2 hl
  have hWtEq : (∫ x, loss x ∂gaussianReal n 1) = ∫ x, L x * loss x ∂P := by
    rw [← unitGaussian_withDensity_ratio m n]
    change (∫ x, loss x ∂P.withDensity (fun x => ENNReal.ofReal (L x))) = _
    have hMeas' : Measurable (fun x => ENNReal.ofReal (L x)) := ENNReal.measurable_ofReal.comp hLmeas
    have hf : ∀ᵐ x ∂P, ENNReal.ofReal (L x) < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
    rw [integral_withDensity_eq_integral_toReal_smul hMeas' hf]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change (ENNReal.ofReal (L x)).toReal • loss x = L x * loss x
      rw [ENNReal.toReal_ofReal (show 0 ≤ L x from Real.exp_nonneg _), smul_eq_mul]
  have hDiff : ((fun x => L x * loss x) - loss) = fun x => (L x-1)*loss x := by
    funext x
    simp only [Pi.sub_apply]
    ring
  have hAbsDiff : Integrable (fun x => |(L x-1)*loss x|) P := by
    have hI := hWt.sub hBase
    rw [hDiff] at hI
    exact hI.abs
  rw [hWtEq, ← integral_sub hWt hBase]
  change |(∫ x, ((fun y => L y * loss y) - loss) x ∂P)| ≤ _
  rw [hDiff]
  calc
    _ ≤ ∫ x, |(L x-1)*loss x| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ x, M * |L x-1| ∂P := by
      refine integral_mono hAbsDiff (hAbs.const_mul M) fun x => ?_
      rw [abs_mul, abs_of_nonneg (hLoss x).1, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hLoss x).2 (abs_nonneg _)
    _ ≤ M * B := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hAbsBound hM

end Paper
