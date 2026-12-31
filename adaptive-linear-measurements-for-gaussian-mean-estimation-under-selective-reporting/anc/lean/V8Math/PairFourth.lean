import V8Math.TailMixed
import V8Math.ArcNumbers

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem integral_five {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b c d e : Ω → ℝ} (ha : Integrable a P) (hb : Integrable b P)
    (hc : Integrable c P) (hd : Integrable d P) (he : Integrable e P) :
    (∫ x, a x+b x+c x+d x+e x ∂P) =
      (∫ x, a x ∂P)+(∫ x, b x ∂P)+(∫ x, c x ∂P)+(∫ x, d x ∂P)+(∫ x, e x ∂P) := by
  have h1 : Integrable (fun x => a x+b x) P := ha.add hb
  have h2 : Integrable (fun x => a x+b x+c x) P := h1.add hc
  have h3 : Integrable (fun x => a x+b x+c x+d x) P := h2.add hd
  rw [integral_add h3 he,integral_add h2 hd,integral_add h1 hc,integral_add ha hb]

theorem capScore_fourth_exact :
    (∫ x, capScore 2 x ^ 4 ∂standardG) = capFourthExact := by
  have he (x : ℝ) : capScore 2 x ^ 4 =
      (16*halfUnit^4)*x^4 + (-64*halfUnit^3)*(x^3*oddGaussianTail x) +
      (96*halfUnit^2)*(x^2*oddGaussianTail x^2) +
      (-64*halfUnit)*(x*oddGaussianTail x^3) + 16*oddGaussianTail x^4 := by
    rw [capScore_two]
    ring
  have h1 : Integrable (fun x => x^3*oddGaussianTail x) standardG :=
    (standardG_power_lp 3).integrable_mul oddGaussianTail_lp
  have h3 : Integrable (fun x => x*oddGaussianTail x^3) standardG :=
    standardG_memLp.integrable_mul (tailPower_lp 3)
  have h4 := (tailPower_lp 4).integrable (by norm_num)
  simp_rw [he]
  rw [integral_five ((standardG_power_int 4).const_mul _) (h1.const_mul _)
      ((mixedTail_int 2 2).const_mul _) (h3.const_mul _) (h4.const_mul _)]
  simp only [integral_const_mul,standardG_fourth,tail_cube_linear,tail_square_square,
    oddGaussianTail_cube_first,oddGaussianTail_moment,capFourthExact]
  norm_num
  ring

theorem capScore_fourth_bound :
    (∫ x, capScore 2 x ^ 4 ∂standardG) < 0.04738 :=
  capScore_fourth_exact.trans_lt capFourthExact_bound

theorem capScore_odd (n : ℕ) (x : ℝ) : capScore n (-x) = -capScore n x := by
  rw [capScore_tail,capScore_tail,neg_div,oddGaussianTail_odd]
  ring

theorem capScore_mean (n : ℕ) : (∫ x, capScore n x ∂standardG) = 0 :=
  integral_odd_standardG (capScore_continuous n).measurable (capScore_odd n)

theorem capScore_two_centered :
    (∫ x, x*capScore 2 x ∂standardG) = 0 := by
  have he (x : ℝ) : x*capScore 2 x = (2*halfUnit)*x^2-2*(x*oddGaussianTail x) := by
    rw [capScore_two]
    ring
  have hi : Integrable (fun x => x*oddGaussianTail x) standardG :=
    standardG_memLp.integrable_mul oddGaussianTail_lp
  simp_rw [he]
  rw [integral_sub (standardG_memLp.integrable_sq.const_mul _) (hi.const_mul _),
    integral_const_mul,integral_const_mul,standardG_second,oddGaussianTail_first,halfUnit]
  ring

theorem capScore_two_second :
    (∫ x, capScore 2 x ^ 2 ∂standardG) = pairScoreVariance := by
  have he (x : ℝ) : capScore 2 x ^ 2 =
      4*(gaussianAverage halfNoise halfNoise rawSignScore x)^2 := by
    rw [capScore_two,half_raw_eq,halfUnit]
    ring
  simp_rw [he]
  rw [integral_const_mul,pairScoreVariance_eq]

end
end V8.RealModel
