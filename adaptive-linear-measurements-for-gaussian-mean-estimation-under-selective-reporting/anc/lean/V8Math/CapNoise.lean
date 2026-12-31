import V8Math.SmoothingBound
import V8Math.SignalBudget

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem signalExcess_mean {t : ℝ} (ht : |t| ≤ 1) :
    (∫ y, signalExcess t y ∂standardG) = 0 := by
  unfold signalExcess
  rw [integral_sub ((signalLikelihood_lp t).integrable (by norm_num)) (integrable_const _),
    signalLikelihood_mass ht,integral_const,probReal_univ,one_smul,sub_self]

theorem signalExcess_first {t : ℝ} (ht : |t| ≤ 1) :
    (∫ y, y * signalExcess t y ∂standardG) = 0 := by
  have hm := signSignal_mean ht
  rw [signSignal_density,integral_withDensity_eq_integral_toReal_smul
    (signalLikelihood_meas t).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hm
  have h0 (y : ℝ) : (ENNReal.ofReal (signalLikelihood t y)).toReal = signalLikelihood t y :=
    ENNReal.toReal_ofReal (signalLikelihood_nonneg ht _)
  simp_rw [h0,smul_eq_mul,mul_comm (signalLikelihood _ _)] at hm
  have hi : Integrable (fun y => y * signalLikelihood t y) standardG :=
    standardG_memLp.integrable_mul (signalLikelihood_lp t)
  simp_rw [signalExcess,mul_sub,mul_one]
  rw [integral_sub hi (standardG_memLp.integrable (by norm_num)),hm,integral_id_gaussianReal,
    sub_zero]

theorem signalEven_ratio {t : ℝ} (ht : 0 < t) (he : t ≤ 0.01) :
    (∫ y, signalEven t y^2 ∂standardG) ≤ 0.02*(0.605*t)^2 := by
  apply (signalEven_bound ht he).trans
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg t),sq_nonneg t]

theorem cap_noise_squared {t a b : ℝ} (ht : 0 < t) (he : t ≤ 0.01) (hab : a^2+b^2 = 1) :
    (∫ y, gaussianAverage a b (signalExcess t) y ^ 2 ∂standardG) ≤
      (0.605*t)^2 * (a^2)^2 * (0.02+0.98*a^2) := by
  have hu : |t| ≤ 1 := by rw [abs_of_pos ht]; linarith
  have h := gaussianAverage_even_bound hab (signalExcess_lp t) (signalExcess_mean hu)
    (signalExcess_first hu) (signalEven_lp t) (fun _ => rfl)
  have ha : a^2 ≤ 1 := by nlinarith [sq_nonneg b]
  have hm := sub_nonneg.mpr (pow_le_pow_of_le_one (sq_nonneg a) ha (by decide : 2 ≤ 3))
  apply h.trans
  exact (add_le_add (mul_le_mul_of_nonneg_left (signalExcess_bound ht he)
    (by positivity : 0 ≤ (a^2)^3))
      (mul_le_mul_of_nonneg_left (signalEven_ratio ht he) hm)).trans_eq (by ring)

/-- Equation (capnoise) in the paper, including both endpoints. -/
theorem cap_noise {t x : ℝ} (ht : 0 < t) (he : t ≤ 0.01) (hx : x ∈ Icc (0:ℝ) 1) :
    √(∫ y, gaussianAverage (√x) (√(1-x)) (signalExcess t) y ^ 2 ∂standardG) ≤
      0.605*t*x*√(0.02+0.98*x) := by
  obtain ⟨h0,h1⟩ := hx
  have hab : (√x)^2 + (√(1-x))^2 = 1 := by
    rw [Real.sq_sqrt h0,Real.sq_sqrt (sub_nonneg.mpr h1)]
    ring
  have h := cap_noise_squared ht he hab
  rw [Real.sq_sqrt h0] at h
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow]
  exact h

end
end V8.RealModel
