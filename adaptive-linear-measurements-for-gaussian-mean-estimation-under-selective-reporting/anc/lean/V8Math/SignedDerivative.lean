import V8Math.SignedProtocol
import V8Math.QuadLipschitz

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel
noncomputable section

def signedWeightSlope (d p : ℝ) := (capBiasUnit*√d)*√(p/Real.exp 1)/(1-p)

theorem signed_gaussian_peak (t : ℝ) :
    |t| * Real.exp (-t^2/2) ≤ Real.exp (-(1:ℝ)/2) := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  have e1 : Real.exp (-t^2/2)^2 = Real.exp (-t^2) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have e2 : Real.exp (-(1:ℝ)/2)^2 = Real.exp (-1) := by
    rw [← Real.exp_natCast_mul]
    norm_num
  rw [mul_pow,sq_abs,e1,e2]
  have ht : t^2 ≤ Real.exp (t^2-1) := by linarith only [Real.add_one_le_exp (t^2-1)]
  have h := mul_le_mul_of_nonneg_right ht (Real.exp_pos (-t^2)).le
  rw [← Real.exp_add] at h
  simpa only [show t^2-1 + -t^2 = -1 by ring] using h

theorem signedWeight_derivative (d p x : ℝ) :
    HasDerivAt (signedWeight d p)
      ((capBiasUnit*√d)*(1/√(1-p))*(p/(1-p)*x) *
        Real.exp (-p*x^2/(2*(1-p)))) x := by
  have h := ((((hasDerivAt_id' x).pow 2).const_mul (-p)).div_const (2*(1-p))).exp
  have he := ((hasDerivAt_const x (1:ℝ)).sub (h.const_mul (1/√(1-p)))).const_mul
    (capBiasUnit*√d)
  convert he using 1
  · funext z
    simp only [signedWeight,Pi.sub_apply,Pi.pow_apply]
  · simp only [Pi.pow_apply,Nat.reduceSub,pow_one,mul_one,Nat.cast_ofNat,zero_sub]
    by_cases hp : 1-p = 0
    · simp [hp]
    · field_simp

theorem signedWeight_derivative_bound {d p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    (x : ℝ) : |(capBiasUnit*√d)*(1/√(1-p))*(p/(1-p)*x) *
      Real.exp (-p*x^2/(2*(1-p)))| ≤ signedWeightSlope d p := by
  have hc : 0 ≤ capBiasUnit*√d := mul_nonneg biasUnit_pos.le (Real.sqrt_nonneg d)
  have hs : 0 < 1-p := sub_pos.mpr hp.2
  let ρ := √(p/(1-p))
  have hρ : 0 < ρ := Real.sqrt_pos_of_pos (div_pos hp.1 hs)
  have hρsq : ρ^2 = p/(1-p) := Real.sq_sqrt (div_nonneg hp.1.le hs.le)
  have h1 : -p*x^2/(2*(1-p)) = -(ρ*x)^2/2 := by
    rw [mul_pow,hρsq]
    field_simp
  have h2 : (capBiasUnit*√d)*(1/√(1-p))*(p/(1-p)*|x|) =
      (capBiasUnit*√d)*(ρ/√(1-p))*|ρ*x| := by
    rw [abs_mul,abs_of_pos hρ,← hρsq]
    ring
  have h3 : (capBiasUnit*√d)*(ρ/√(1-p))*Real.exp (-(1:ℝ)/2) =
      signedWeightSlope d p := by
    have h : ρ/√(1-p)*Real.exp (-(1:ℝ)/2) = √(p/Real.exp 1)/(1-p) := by
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow,div_pow,hρsq,Real.sq_sqrt hs.le,← Real.exp_natCast_mul,div_pow,
        Real.sq_sqrt (div_nonneg hp.1.le (Real.exp_pos _).le)]
      norm_num
      rw [Real.exp_neg]
      field_simp
    unfold signedWeightSlope
    rw [mul_assoc,h,mul_div_assoc]
  rw [abs_mul,abs_mul (capBiasUnit*√d*(1/√(1-p))),abs_mul (capBiasUnit*√d),
    abs_mul (p/(1-p)),abs_of_nonneg hc,
    abs_of_nonneg (by positivity : 0 ≤ 1/√(1-p)),
    abs_of_nonneg (div_nonneg hp.1.le hs.le),abs_of_pos (Real.exp_pos _),h1,h2,← h3,
    mul_assoc ((capBiasUnit*√d)*(ρ/√(1-p)))]
  exact mul_le_mul_of_nonneg_left (signed_gaussian_peak (ρ*x)) (by positivity)

theorem signedWeight_change {d p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    (x y : ℝ) : |signedWeight d p x-signedWeight d p y| ≤ signedWeightSlope d p*|x-y| := by
  have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (signedWeight_derivative d p z).hasDerivWithinAt)
    (fun z _ => by rw [Real.norm_eq_abs]; exact signedWeight_derivative_bound hp z)
    (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs] using h

end
end V8.RealModel
