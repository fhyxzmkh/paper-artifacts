import V8Math.SlopeAverage

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem standardG_power_int (n : ℕ) : Integrable (fun x => x^n) standardG :=
  (standardG_power_lp n).integrable (by norm_num)

theorem standardG_recurrence (n : ℕ) :
    (∫ x, x^(n+2) ∂standardG) = (n+1:ℝ) * ∫ x, x^n ∂standardG := by
  have he (x : ℝ) : x^(n+2) = x*x^(n+1) := pow_succ' x (n+1)
  have hi := standardG_power_int (n+2)
  simp_rw [he] at hi ⊢
  rw [gaussian_stein (standardG_power_int (n+1)) ((standardG_power_int n).const_mul (n+1:ℝ)) hi,
    integral_const_mul]
  intro x
  simpa [Pi.pow_def] using (hasDerivAt_id' x).pow (n+1)

theorem standardG_fourth : (∫ x, x^4 ∂standardG) = 3 := by
  norm_num [standardG_recurrence 2,standardG_second]

theorem standardG_sixth : (∫ x, x^6 ∂standardG) = 15 := by
  norm_num [standardG_recurrence 4,standardG_fourth]

theorem tailPower_lp (n : ℕ) : MemLp (fun x => oddGaussianTail x^n) 2 standardG := by
  apply MemLp.of_bound (oddGaussianTail_meas.pow_const n).aestronglyMeasurable 1
  exact ae_of_all _ fun x => by
    rw [norm_pow,Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) (oddGaussianTail_bound _)

theorem mixedTail_int (n k : ℕ) :
    Integrable (fun x => x^n * oddGaussianTail x^k) standardG :=
  (standardG_power_lp n).integrable_mul (tailPower_lp k)

theorem tail_cube_linear :
    (∫ x, x^3*oddGaussianTail x ∂standardG) = (5/2)*halfUnit := by
  let f := fun x => x^2 * oddGaussianTail x + (1/2)*(x*tailSlope x)
  let g := fun x => 2*(x*oddGaussianTail x) + (1/2)*tailSlope x - x^3*oddGaussianTail x
  have hf : Integrable f standardG :=
    ((standardG_power_lp 2).integrable_mul oddGaussianTail_lp).add
      ((standardG_memLp.integrable_mul tailSlope_lp).const_mul (1/2:ℝ))
  have hi : Integrable (fun x => x*oddGaussianTail x) standardG :=
    standardG_memLp.integrable_mul oddGaussianTail_lp
  have hj := tailSlope_lp.integrable (by norm_num)
  have hk : Integrable (fun x => x^3*oddGaussianTail x) standardG :=
    (standardG_power_lp 3).integrable_mul oddGaussianTail_lp
  have ha : Integrable (fun x => 2*(x*oddGaussianTail x)+(1/2)*tailSlope x) standardG :=
    (hi.const_mul _).add (hj.const_mul _)
  have hg : Integrable g standardG := ha.sub hk
  have hd (x : ℝ) : HasDerivAt f (x*f x+g x) x := by
    have h : HasDerivAt oddGaussianTail (tailSlope x) x := dOddGaussianTail x
    unfold f g
    convert (((hasDerivAt_id' x).pow 2).mul h).add
      (((hasDerivAt_id' x).mul (dTailSlope x)).const_mul (1/2:ℝ)) using 1
    norm_num
    ring
  have hh := gaussian_integrate_parts hf hg hd
  unfold g at hh
  rw [integral_sub ha hk,integral_add (hi.const_mul _) (hj.const_mul _),integral_const_mul,
    integral_const_mul,oddGaussianTail_first,tailSlope_mean,mul_comm halfNoise,← halfUnit] at hh
  linarith

theorem tail_square_square :
    (∫ x, x^2*oddGaussianTail x^2 ∂standardG) = 1/3+2/(π*√3) := by
  let f := fun x => x*oddGaussianTail x^2 + oddGaussianTail x*tailSlope x
  let g := fun x => oddGaussianTail x^2 + tailSlope x^2 - x^2*oddGaussianTail x^2
  have hf : Integrable f standardG :=
    (standardG_memLp.integrable_mul (tailPower_lp 2)).add
      (oddGaussianTail_lp.integrable_mul tailSlope_lp)
  have hi : Integrable (fun x => oddGaussianTail x^2 + tailSlope x^2) standardG :=
    oddGaussianTail_lp.integrable_sq.add tailSlope_lp.integrable_sq
  have hg : Integrable g standardG := hi.sub (mixedTail_int 2 2)
  have hd (x : ℝ) : HasDerivAt f (x*f x+g x) x := by
    have h : HasDerivAt oddGaussianTail (tailSlope x) x := dOddGaussianTail x
    unfold f g
    convert ((hasDerivAt_id' x).mul (h.pow 2)).add (h.mul (dTailSlope x)) using 1
    norm_num
    ring
  have hh := gaussian_integrate_parts hf hg hd
  unfold g at hh
  rw [integral_sub hi (mixedTail_int 2 2),integral_add oddGaussianTail_lp.integrable_sq
    tailSlope_lp.integrable_sq,oddGaussianTail_moment,tailSlope_second] at hh
  norm_num at hh
  linarith

end
end V8.RealModel
