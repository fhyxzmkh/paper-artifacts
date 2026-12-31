import V8Math.PairNumerics

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem bounded_shift_int {f : ℝ → ℝ} {K : ℝ} (mf : Measurable f)
    (hf : ∀ x, |f x| ≤ K) (a : ℝ) : Integrable (fun y => f (y+a)) standardG :=
  Integrable.of_bound (mf.comp (measurable_id.add_const _)).aestronglyMeasurable K
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs];exact hf _)

theorem pairJ_bound (x : ℝ) : |pairJ x| ≤ 6 := by
  have h : oddGaussianTail x ^ 2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (oddGaussianTail_bound x) 2
  obtain ⟨h1,h2⟩ := abs_le.mp (pairQ_bound x)
  rw [pairJ,abs_le]
  exact ⟨by nlinarith,by linarith⟩

theorem pairWeight_expand (t x : ℝ) :
    pairWeight t x ^ 2 = 1 + -(4*t)*oddGaussianTail x + t^2*pairJ x -
      4*t^3*pairCross x + t^4*pairQ x^2 := by
  unfold pairWeight pairJ pairCross
  ring

theorem pairWeight_integral (t a : ℝ) :
    (∫ x, pairWeight t (x+a)^2 ∂standardG) =
      1 + -(4*t)*(∫ x, oddGaussianTail (x+a) ∂standardG) +
        t^2*(∫ x, pairJ (x+a) ∂standardG) - 4*t^3*(∫ x, pairCross (x+a) ∂standardG) +
        t^4*(∫ x, pairQ (x+a)^2 ∂standardG) := by
  have h1 := (bounded_shift_int oddGaussianTail_meas oddGaussianTail_bound a).const_mul (-(4*t))
  have h2 := (bounded_shift_int pairJ_meas pairJ_bound a).const_mul (t^2)
  have h3 := (bounded_shift_int pairCross_meas pairCross_bound a).const_mul (4*t^3)
  have h4 := (bounded_shift_int (pairQ_meas.pow_const (2:ℕ))
    (K := 1) (fun x => by rw [abs_pow];exact pow_le_one₀ (abs_nonneg _) (pairQ_bound _)) a).const_mul
      (t^4)
  have ha : Integrable (fun x => 1 + -(4*t)*oddGaussianTail (x+a)) standardG :=
    (integrable_const 1).add h1
  have hb : Integrable (fun x => 1 + -(4*t)*oddGaussianTail (x+a) + t^2*pairJ (x+a)) standardG :=
    ha.add h2
  have hc : Integrable (fun x => 1 + -(4*t)*oddGaussianTail (x+a) + t^2*pairJ (x+a) -
      4*t^3*pairCross (x+a)) standardG := hb.sub h3
  simp_rw [pairWeight_expand]
  rw [integral_add hc h4,integral_sub hb h3,integral_add ha h2,integral_add (integrable_const _) h1,
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul,integral_const_mul,
    integral_const_mul]

theorem pairWeight_bound {t : ℝ} (ht : 0 < t) (he : t ≤ 0.01) :
    (∫ x, pairWeight t (x+pairOffset t)^2 ∂standardG) ≤ pairPolynomial t := by
  have h2 : (∫ x, pairJ (x+pairOffset t) ∂standardG) ≤ 4/3+2.11*t^2 :=
    by linarith only [(abs_le.mp (pairJ_change_bound ht he)).2]
  have h3 := pairCross_nonneg (pairOffset_pos ht).le
  have h4 : (∫ x, pairQ (x+pairOffset t)^2 ∂standardG) ≤ 1 := by
    have hq (x) : |pairQ x ^ 2| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (pairQ_bound _)
    have h := integral_mono (bounded_shift_int (pairQ_meas.pow_const (2:ℕ)) hq (pairOffset t))
      (integrable_const (1:ℝ)) (fun x => (le_abs_self _).trans (hq _))
    rwa [integral_const,probReal_univ,one_smul] at h
  rw [pairWeight_integral,pairPolynomial]
  have h1 := pair_linear_term ht
  rw [neg_div] at h1
  linarith only [h1,mul_le_mul_of_nonneg_left h2 (sq_nonneg t),
    mul_nonneg (by positivity : 0 ≤ t^3) h3,mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ t^4)]

end
end V8.RealModel
