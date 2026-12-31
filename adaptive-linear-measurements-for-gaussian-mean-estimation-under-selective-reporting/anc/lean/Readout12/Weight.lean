import V8Math.SignedMomentNumbers

open Real MeasureTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace V8.RealModel.Readout12

noncomputable section

/-- The weight already used by the exact real-valued capped protocol. -/
def readoutWeight : ℝ → ℝ := signedWeight 2 0.497

private def weightScale : ℝ := (capBiasUnit * √(2 : ℝ)) * (1 / √(1 - 0.497))
private def weightRatio : ℝ := 0.497 / (1 - 0.497)

def readoutWeightDeriv (x : ℝ) : ℝ :=
  weightScale * weightRatio * x * exp (-(weightRatio * x^2) / 2)

def readoutWeightDeriv₂ (x : ℝ) : ℝ :=
  weightScale * weightRatio * (1 - weightRatio * x^2) * exp (-(weightRatio * x^2) / 2)

theorem readoutWeight_meas : Measurable readoutWeight := signedWeight_meas _ _

private theorem weight_inverse_sqrt_bound : (1 : ℝ) / √(1 - 0.497) ≤ 1.411 := by
  have hlo : (0.709 : ℝ) ≤ √(1 - 0.497) := Real.le_sqrt_of_sq_le (by norm_num)
  have hp : 0 < √(1 - 0.497) := lt_of_lt_of_le (by norm_num) hlo
  exact (div_le_iff₀ hp).mpr (by linarith only [hlo])

theorem readoutWeight_range (x : ℝ) : readoutWeight x ∈ Icc (-0.47) 1.13 := by
  have hc : 0 ≤ capBiasUnit * √(2 : ℝ) := by positivity [biasUnit_pos]
  have he : exp (-(0.497 : ℝ) * x^2 / (2 * (1 - 0.497))) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)) (by norm_num)
  have hu := (mul_le_of_le_one_right (by positivity : (0 : ℝ) ≤ 1 / √(1 - 0.497))
      he).trans weight_inverse_sqrt_bound
  have hl : (-0.411 : ℝ) * (capBiasUnit * √2) ≤ readoutWeight x := by
    rw [readoutWeight, signedWeight, mul_comm (-0.411 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) hc
  refine ⟨?_, ?_⟩
  · linarith only [hl, signed_c_two_numeric]
  · exact (le_abs_self _).trans ((signedWeight_bound (by constructor <;> norm_num) x).trans
      signed_c_two_numeric)

theorem readoutWeight_sq_lt (x : ℝ) : readoutWeight x ^ 2 < 1.274 := by
  have hv := pow_le_pow_left₀ (abs_nonneg _) (signedWeight_bound (d := 2) (p := 0.497)
    (by constructor <;> norm_num) x) 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hv
  change signedWeight 2 0.497 x ^ 2 < _
  linarith only [hv, biasUnit_bounds.2.1]

theorem readoutWeight_deriv (x : ℝ) :
    HasDerivAt readoutWeight (readoutWeightDeriv x) x := by
  have hE : -(weightRatio * x^2) / 2 = -(0.497 : ℝ) * x^2 / (2 * (1 - 0.497)) := by
    unfold weightRatio
    ring
  unfold readoutWeightDeriv
  rw [hE]
  convert signedWeight_derivative 2 0.497 x using 1
  · rfl
  · unfold weightScale weightRatio
    ring

theorem readoutWeight_lipschitz (x y : ℝ) :
    |readoutWeight x - readoutWeight y| ≤ |x-y| := by
  exact (signedWeight_change (d := 2) (p := 0.497) (by constructor <;> norm_num) x y).trans
    (mul_le_of_le_one_left (abs_nonneg _) (signed_slope_two_numeric.trans (by norm_num)))

theorem readoutWeight_deriv_bound (x : ℝ) : |readoutWeightDeriv x| ≤ 1 := by
  rw [← (readoutWeight_deriv x).deriv,
    show deriv readoutWeight x = (capBiasUnit*√2)*(1/√(1-0.497))*(0.497/(1-0.497)*x) *
      exp (-0.497*x^2/(2*(1-0.497))) from (signedWeight_derivative 2 0.497 x).deriv]
  exact (signedWeight_derivative_bound (d := 2) (p := 0.497)
    (by constructor <;> norm_num) x).trans (signed_slope_two_numeric.trans (by norm_num))

theorem readoutWeight_deriv₂ (x : ℝ) :
    HasDerivAt readoutWeightDeriv (readoutWeightDeriv₂ x) x := by
  have he (t : ℝ) : -(weightRatio * t^2) / 2 = (-weightRatio/2) * t^2 := by ring
  have hE := (((hasDerivAt_id' x).pow 2).const_mul (-weightRatio/2)).exp
  have hL := (hasDerivAt_id' x).const_mul (weightScale * weightRatio)
  convert hL.mul hE using 1
  · funext t
    simp [readoutWeightDeriv, he]
  · simp [readoutWeightDeriv₂, he]
    ring

/-- The global bound for the Gaussian factor in the second derivative. -/
theorem gaussian_second_factor_bound {z : ℝ} (hz : 0 ≤ z) :
    |1-z| * exp (-z/2) ≤ 1 := by
  by_cases h : z ≤ 1
  · have he : exp (-z/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [abs_of_nonneg (by linarith : 0 ≤ 1-z)]
    exact (mul_le_of_le_one_right (by linarith) he).trans (by linarith)
  · have ha : (z-1)/2 ≤ exp (z/2-3/2) := by
      linarith only [Real.add_one_le_exp (z/2-3/2)]
    have hb : (2:ℝ) ≤ exp (3/2) := by linarith only [Real.add_one_le_exp (3/2)]
    have hc : z-1 ≤ exp (z/2) := by
      calc
        z-1 = 2*((z-1)/2) := by ring
        _ ≤ exp (3/2) * exp (z/2-3/2) := mul_le_mul hb ha (by linarith) (by positivity)
        _ = _ := by rw [← exp_add]; congr 1; ring
    rw [abs_of_nonpos (by linarith : 1-z ≤ 0), show -(1-z) = z-1 by ring]
    calc
      _ ≤ exp (z/2) * exp (-z/2) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 1 := by rw [← exp_add, show z/2 + -z/2 = 0 by ring, exp_zero]

theorem readoutWeight_deriv₂_bound (x : ℝ) : |readoutWeightDeriv₂ x| ≤ 1.6 := by
  have hR : 0 ≤ weightRatio := by norm_num [weightRatio]
  have hS : 0 ≤ weightScale := by unfold weightScale; positivity [biasUnit_pos]
  have hM : weightScale * weightRatio ≤ 1.6 := by
    calc
      _ ≤ (1.13 * 1.411) * weightRatio :=
        mul_le_mul_of_nonneg_right (mul_le_mul signed_c_two_numeric weight_inverse_sqrt_bound
          (by positivity) (by norm_num)) hR
      _ ≤ _ := by norm_num [weightRatio]
  unfold readoutWeightDeriv₂
  rw [abs_mul, abs_of_pos (exp_pos _), abs_mul, abs_of_nonneg (mul_nonneg hS hR), mul_assoc]
  exact (mul_le_of_le_one_right (mul_nonneg hS hR)
    (gaussian_second_factor_bound (mul_nonneg hR (sq_nonneg x)))).trans hM

theorem readoutWeightDeriv_lipschitz (x y : ℝ) :
    |readoutWeightDeriv x - readoutWeightDeriv y| ≤ 1.6 * |x-y| := by
  have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (readoutWeight_deriv₂ z).hasDerivWithinAt)
    (fun z _ => by rw [Real.norm_eq_abs]; exact readoutWeight_deriv₂_bound z)
    (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs] using h

/-- Second-order error after subtracting the first derivative at the input. -/
theorem readoutWeight_taylor (x y : ℝ) :
    |readoutWeight y - readoutWeight x - readoutWeightDeriv x * (y-x)| ≤ 0.8 * (y-x)^2 := by
  let d := y-x
  let R := fun s : ℝ => readoutWeight (x+s*d) - readoutWeight x - (readoutWeightDeriv x*d)*s
  let H := fun s : ℝ => (0.8*d^2)*s^2
  have hR (s : ℝ) : HasDerivAt R ((readoutWeightDeriv (x+s*d)-readoutWeightDeriv x)*d) s := by
    have hS := ((hasDerivAt_id' s).mul_const d).const_add x
    have hC := (readoutWeight_deriv (x+s*d)).comp s hS
    have he := (hC.sub_const (readoutWeight x)).sub ((hasDerivAt_id' s).const_mul (readoutWeightDeriv x*d))
    convert he using 1
    · rfl
    · ring
  have hH (s : ℝ) : HasDerivAt H (1.6*d^2*s) s := by
    convert ((hasDerivAt_id' s).pow 2).const_mul (0.8*d^2) using 1
    ring
  have hb (s : ℝ) (hs : 0 ≤ s) :
      |(readoutWeightDeriv (x+s*d)-readoutWeightDeriv x)*d| ≤ 1.6*d^2*s := by
    rw [abs_mul]
    calc
      _ ≤ (1.6 * |x+s*d-x|)*|d| :=
        mul_le_mul_of_nonneg_right (readoutWeightDeriv_lipschitz _ _) (abs_nonneg _)
      _ = _ := by
        rw [show x+s*d-x = s*d by ring, abs_mul, abs_of_nonneg hs, ← sq_abs d]
        ring
  have hplus : MonotoneOn (fun s => H s + R s) (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (0:ℝ) 1)
    · exact (fun s => ((hH s).add (hR s)).continuousAt) |> continuous_iff_continuousAt.mpr
        |>.continuousOn
    · intro s _
      exact ((hH s).add (hR s)).differentiableAt.differentiableWithinAt
    · intro s hs
      change 0 ≤ deriv (H + R) s
      rw [((hH s).add (hR s)).deriv]
      linarith only [(abs_le.mp (hb s (interior_subset hs).1)).1]
  have hminus : MonotoneOn (fun s => H s - R s) (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (0:ℝ) 1)
    · exact (fun s => ((hH s).sub (hR s)).continuousAt) |> continuous_iff_continuousAt.mpr
        |>.continuousOn
    · intro s _
      exact ((hH s).sub (hR s)).differentiableAt.differentiableWithinAt
    · intro s hs
      change 0 ≤ deriv (H - R) s
      rw [((hH s).sub (hR s)).deriv]
      linarith only [(abs_le.mp (hb s (interior_subset hs).1)).2]
  have hl := hplus (show (0:ℝ) ∈ Icc (0:ℝ) 1 by constructor <;> norm_num)
    (show (1:ℝ) ∈ Icc (0:ℝ) 1 by constructor <;> norm_num) zero_le_one
  have hu := hminus (show (0:ℝ) ∈ Icc (0:ℝ) 1 by constructor <;> norm_num)
    (show (1:ℝ) ∈ Icc (0:ℝ) 1 by constructor <;> norm_num) zero_le_one
  have hR0 : R 0 = 0 := by simp [R]
  have hR1 : R 1 = readoutWeight y - readoutWeight x - readoutWeightDeriv x * (y-x) := by
    simp only [R, one_mul, mul_one, d]
    rw [show x+(y-x) = y by ring]
  have hH0 : H 0 = 0 := by simp [H]
  have hH1 : H 1 = 0.8 * (y-x)^2 := by simp [H,d]
  dsimp only at hl hu
  rw [hR0, hR1, hH0, hH1] at hl hu
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end

end V8.RealModel.Readout12
