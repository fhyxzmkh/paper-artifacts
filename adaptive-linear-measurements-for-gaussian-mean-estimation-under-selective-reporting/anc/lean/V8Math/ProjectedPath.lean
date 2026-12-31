import V8Math.BridgeRegular
import V8Math.BridgeBand

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel
noncomputable section

namespace TailBridge

variable {b : TailBridge}

/-- The half log likelihood ratio of the two report laws in F.1. -/
def projectedLogRatio (b : TailBridge) (x : ℝ) :=
  log (b.pdf 1 x / b.pdf (-1) x) / 2

namespace Safe

variable {l : ℝ} (hs : b.Safe l)
include hs

private theorem projected_log_ratio_right {x : ℝ} (hx : b.t ≤ x) :
    b.projectedLogRatio x = b.excess x := by
  have he (a : ℝ) : log (b.pdf a x) = log b.c + a*b.excess x + log (phi x) := by
    rw [pdf, rel, b.weight_right a hx,
      log_mul (mul_ne_zero b.cp.ne' (exp_pos _).ne') (phi_pos _).ne',
      log_mul b.cp.ne' (exp_pos _).ne', log_exp]
  rw [projectedLogRatio,
    log_div (hs.pdf_pos (show |(1:ℝ)| ≤ 1 by norm_num) x).ne'
      (hs.pdf_pos (show |(-1:ℝ)| ≤ 1 by norm_num) x).ne', he, he]
  ring

private theorem projected_log_ratio_neg (x : ℝ) : b.projectedLogRatio (-x) = -b.projectedLogRatio x := by
  have hp := (hs.pdf_pos (show |(1:ℝ)| ≤ 1 by norm_num) x).ne'
  have hn := (hs.pdf_pos (show |(-1:ℝ)| ≤ 1 by norm_num) x).ne'
  rw [projectedLogRatio, projectedLogRatio, b.pdf_neg, b.pdf_neg, neg_neg, log_div hn hp, log_div hp hn]
  ring

/-- The path score agrees exactly with the half log likelihood ratio on both tails. -/
theorem projected_score_tail {a x : ℝ} (ha : |a| ≤ 1) (hx : b.t ≤ |x|) :
    b.score a x = b.projectedLogRatio x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx
    rw [hs.score_right ha hx, hs.projected_log_ratio_right hx]
  · rw [abs_of_nonpos h] at hx
    have hr := hs.projected_log_ratio_neg (-x)
    rw [neg_neg, hs.projected_log_ratio_right hx] at hr
    rw [hs.score_left ha (le_neg.mpr hx), hr]

end Safe

/-- Row inequalities in F.1 imply path regularity and the two endpoint band memberships. -/
theorem projected_finite_path (ht : b.h ≤ b.t)
    (hwidth : b.h * b.t = log 3 / 2) (hscale : b.c = √(3/4) * exp (-b.h^2/2))
    (hcenter : b.k 1 * b.t ≤ b.d 1)
    (hslope : (b.d 1 + b.dMax) / b.t + b.k 1 ≤ b.h) :
    b.path.Regular ∧ InBand b.h (1/2) (b.law 1) ∧ InBand (-b.h) (1/2) (b.law (-1)) := by
  have hcal : b.Calibrated (1/2) := by
    refine ⟨by norm_num, ?_, ?_⟩
    · rw [hwidth, radius]
      norm_num
    · rw [hscale, center, sub_eq_add_neg, exp_add]
      congr 1
      · rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num : 0 < (3:ℝ)/4)]
        congr 1
        rw [show (1:ℝ) - (1/2)^2 = 3/4 by norm_num]
        ring
      · congr 1
        ring
  have hs := b.safe_of_positive hcenter hslope
  exact ⟨hs.regular ht, hs.bands hcal⟩

end TailBridge

end
end V8.RealModel
