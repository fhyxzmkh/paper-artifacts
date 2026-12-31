import V8Math.RampTail

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {d z : ℝ}

theorem rampQ_zero : Q 0 = 1/2 := by
  have h := standardG_tail_symmetry 0
  rw [neg_zero] at h
  linarith

theorem rampQ_density (hz : 0 ≤ z) : capBiasUnit * Q z ≤ phi z := by
  have h := H_mono hz
  rw [H,H,rampQ_zero,div_le_div_iff₀ (by norm_num) (Q_pos z)] at h
  rw [← capBiasUnit_density]
  linarith

theorem ramp_tail_bracket (hd : 0 < d) (hz : 0 ≤ z) :
    millBeta d*Q z - rampSlopeTail d z ∈ Icc (0:ℝ) (millBeta d*Q z) := by
  have hb : d*millBeta d = 1-2*Q d := by
    rw [ramp_first hd,oddGaussianTail,standardG_tail_symmetry]
    ring
  rw [ramp_slope_tail d hz]
  constructor
  · rw [sub_nonneg,div_le_iff₀ hd]
    rcases le_total d z with h|h
    · rw [max_eq_left h,sub_self]
      have hq := Q_anti.antitone hd.le
      rw [rampQ_zero] at hq
      linarith only [mul_nonneg (show 0 ≤ d*millBeta d by linarith only [hb,hq]) (Q_pos z).le]
    rw [max_eq_right h]
    have hq := Q_anti.antitone hz
    rw [rampQ_zero] at hq
    linarith only [congrArg (fun t => t*Q z) hb,
      mul_nonneg (show 0 ≤ 1-2*Q z by linarith) (Q_pos d).le]
  exact sub_le_self _ (div_nonneg (sub_nonneg.mpr (Q_anti.antitone (le_max_left _ _))) hd.le)

theorem ramp_mass_tail (d z : ℝ) : |rampMassTail d z| ≤ Q z := by
  have hi := (millRamp_shape d).int.abs
  have hb := setIntegral_mono_on (hi.integrableOn (s := Ioi z)) (integrable_const 1)
    measurableSet_Ioi (fun x _ => millRamp_bound d x)
  rw [setIntegral_const,smul_eq_mul,mul_one,real_tail,sub_zero] at hb
  exact (abs_integral_le_integral_abs).trans hb

theorem rampBeta_nonneg (hd : 0 < d) : 0 ≤ millBeta d := by
  have h := oddGaussianTail_nonneg hd.le
  rw [← ramp_first hd] at h
  exact nonneg_of_mul_nonneg_right h hd

theorem ramp_numeric_bracket {t : ℝ} (ht : |t| ≤ 0.012) (hd : 0 < d) (hz : 0 ≤ z) :
    |t*(millBeta d*Q z-rampSlopeTail d z)-t^2*millBeta d*rampMassTail d z| ≤
      1.025*0.012*(phi z*rampWeight t d z) := by
  have hb := ramp_tail_bracket hd hz
  have hm := rampBeta_nonneg hd
  have hq := (mul_le_mul_of_nonneg_right (ramp_beta_bounds hd).2 (Q_pos z).le).trans (rampQ_density hz)
  have h₁ := mul_le_mul ht (hb.2.trans hq) hb.1 (by norm_num)
  have h₂ : t^2 ≤ 0.012^2 := by nlinarith [sq_abs t,abs_nonneg t]
  have h₃ := (mul_le_mul_of_nonneg_left (ramp_mass_tail d z) hm).trans hq
  have h₄ := mul_le_mul h₂ h₃ (by positivity) (by norm_num)
  have h₅ := mul_le_mul_of_nonneg_left (rampWeight_range ht d z).1 (phi_pos z).le
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg hb.1,abs_mul,abs_of_nonneg (mul_nonneg (sq_nonneg _) hm)]
  linarith only [h₁,h₄,h₅,phi_pos z]

end
end V8.RealModel
