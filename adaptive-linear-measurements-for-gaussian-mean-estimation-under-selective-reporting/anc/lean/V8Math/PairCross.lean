import V8Math.PairJChange

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def pairCross (x : ℝ) := oddGaussianTail x * pairQ x
def absPairCross (x : ℝ) := |oddGaussianTail x| * pairQ x

theorem pairCross_odd (x : ℝ) : pairCross (-x) = -pairCross x := by
  rw [pairCross,pairCross,oddGaussianTail_odd,pairQ_even,neg_mul]

theorem pairCross_meas : Measurable pairCross := oddGaussianTail_meas.mul pairQ_meas

theorem pairCross_bound (x : ℝ) : |pairCross x| ≤ 1 := by
  rw [pairCross,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (pairQ_bound _)).trans (oddGaussianTail_bound _)

theorem pairCross_lp : MemLp pairCross 2 standardG :=
  MemLp.of_bound pairCross_meas.aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact pairCross_bound x)

theorem absPairCross_int : Integrable absPairCross standardG := by
  have h := oddGaussianTail_meas
  have m : Measurable absPairCross := by
    have mq := pairQ_meas
    unfold absPairCross
    fun_prop
  apply Integrable.of_bound m.aestronglyMeasurable 1
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,absPairCross,abs_mul,abs_abs,← abs_mul]
    exact pairCross_bound _

theorem absPairCross_mean : (∫ x, absPairCross x ∂standardG) = 1/6 := by
  have he (x) : absPairCross x =
      2*oddGaussianTail x^2 - |oddGaussianTail x| ^ 1 := by
    rw [absPairCross,pairQ,pow_one,← sq_abs]
    ring
  simp_rw [he]
  rw [integral_sub (oddGaussianTail_lp.integrable_sq.const_mul _) (oddGaussianTail_abs_int 1),
    integral_const_mul,oddGaussianTail_moment,oddGaussianTail_abs_moment]
  norm_num

theorem oddGaussianTail_mid : ∃ b : ℝ, 0 ≤ b ∧ oddGaussianTail b = 1/2 := by
  have h : Continuous oddGaussianTail :=
    continuous_iff_continuousAt.mpr fun x => (dOddGaussianTail x).continuousAt
  have hl : (1:ℝ)/2 ≤ oddGaussianTail 1 := by
    linarith only [(oddGaussianTail_bounds zero_le_one).1,biasUnit_bounds.2.2.1]
  obtain ⟨b,hb,he⟩ := intermediate_value_Icc (zero_le_one : (0:ℝ) ≤ 1)
    h.continuousOn (show (1:ℝ)/2 ∈ Icc (oddGaussianTail 0) (oddGaussianTail 1) from
      ⟨by rw [oddGaussianTail_zero];norm_num,hl⟩)
  exact ⟨b,hb.1,he⟩

theorem oddTilt_mono {a : ℝ} (ha : 0 ≤ a) : Monotone (oddTilt a) := by
  intro x y hxy
  unfold oddTilt shiftLikelihood
  have h1 : a*x ≤ a*y := mul_le_mul_of_nonneg_left hxy ha
  have h2 : -a*y ≤ -a*x := by linarith only [h1]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [h1])) (by norm_num))
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [h2])) (by norm_num))

theorem pairCross_one_change {a b : ℝ} (ha : 0 ≤ a) (hb : oddGaussianTail b = 1/2)
    (x : ℝ) : oddTilt a b * absPairCross x ≤ oddTilt a x * pairCross x := by
  have h1 : oddGaussianTail |x| = |oddGaussianTail x| := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx,abs_of_nonneg (oddGaussianTail_nonneg hx)]
    · rw [abs_of_nonpos hx,oddGaussianTail_odd,abs_of_nonpos (by
        linarith [oddGaussianTail_strictMono.monotone hx,oddGaussianTail_zero])]
  have h2 : oddTilt a x * pairCross x = oddTilt a |x| * absPairCross x := by
    rw [absPairCross,← h1,pairCross]
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx,oddTilt_odd,oddGaussianTail_odd];ring
  rw [h2]
  rcases le_total b |x| with hx|hx
  · have hh := oddGaussianTail_strictMono.monotone hx
    rw [hb,h1] at hh
    exact mul_le_mul_of_nonneg_right (oddTilt_mono ha hx) (mul_nonneg (abs_nonneg _)
      (show 0 ≤ pairQ x by rw [pairQ];linarith))
  · have hh := oddGaussianTail_strictMono.monotone hx
    rw [hb,h1] at hh
    exact mul_le_mul_of_nonpos_right (oddTilt_mono ha hx) (mul_nonpos_of_nonneg_of_nonpos
      (abs_nonneg _) (show pairQ x ≤ 0 by rw [pairQ];linarith))

theorem pairCross_nonneg {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ ∫ x, pairCross (x+a) ∂standardG := by
  obtain ⟨b,hb,he⟩ := oddGaussianTail_mid
  have h0 : 0 ≤ oddTilt a b := by
    have h := oddTilt_mono ha hb
    have hx := oddTilt_odd a 0
    rw [neg_zero] at hx
    linarith
  have hi : Integrable (fun x => oddTilt a x*pairCross x) standardG :=
    (oddTilt_lp a).integrable_mul pairCross_lp
  have h := integral_mono (absPairCross_int.const_mul (oddTilt a b)) hi
    (pairCross_one_change ha he)
  rw [integral_const_mul,absPairCross_mean] at h
  have hv : (∫ x, evenTilt a x*pairCross x ∂standardG) = 0 := by
    simp_rw [mul_comm (evenTilt _ _)]
    exact gaussian_odd_cross pairCross_meas (evenTilt_meas a) pairCross_odd (evenTilt_even _)
  rw [shift_mean_components a pairCross_meas pairCross_lp,hv,zero_add]
  exact (mul_nonneg h0 (by norm_num)).trans h

end
end V8.RealModel
