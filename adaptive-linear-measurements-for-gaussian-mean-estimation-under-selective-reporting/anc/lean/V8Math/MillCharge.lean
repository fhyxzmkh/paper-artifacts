import V8Math.MillLimits

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {B : J → Option I → ℝ} {d : ℝ} {p : ℕ}
    {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem MillRange.sq_shift {N : ℕ} (h : MillRange N p d) :
    (0.012*millBeta d)^2 ≤ millUnit^2 :=
  pow_le_pow_left₀ (h.shift.1.le.trans h.shift.2.1) h.shift.2.2 2

theorem mill_observed_charge (h : MillRange (Fintype.card I) p d)
    (hs : CenterSpace 0.1 B) (ho : OrthoRows B) (hm : Fintype.card J ≤ p)
    (hp : CenterAlt P (0.012*millBeta d) (millY 0.012 d/2))
    (hq : CenterAlt Q (0.012*millBeta d) (millY 0.012 d/2)) :
    signPower P Q B ≤ (p-1:ℝ)*millY 0.012 d + millB d*millV B (0.012*millBeta d) 0.1^2 := by
  have hu := h.shift.1.trans_le h.shift.2.1
  have hy := (mill_small_y h.D).1
  have hk : (Fintype.card J:ℝ) ≤ p := by exact_mod_cast hm
  have hh : (0.012*millBeta d) * millV B (0.012*millBeta d) 0.1 = 0.1*leftoverSd B none := by
    rw [millV,centerLoad,mul_div_cancel₀ _ hu.ne']
  have hb : leftoverSd B none^2 ≤ 100*millUnit^2*millV B (0.012*millBeta d) 0.1^2 := by
    have hh' := congrArg (fun t : ℝ => t^2) hh
    linarith only [hh',mul_le_mul_of_nonneg_right h.sq_shift
      (sq_nonneg (millV B (0.012*millBeta d) 0.1))]
  have he : sampleTrace B ≤ p-1+100*millUnit^2*millV B (0.012*millBeta d) 0.1^2 := by
    rw [center_observed_trace ho]
    linarith only [hb,hk,center_sd_square (hs.available ho)]
  have ht := signPower_bound ho hp hq (by positivity)
  unfold millB
  linarith only [ht,mul_le_mul_of_nonneg_right he hy]

theorem mill_rank_power (h : MillRange (Fintype.card I) p d)
    (hs : CenterSpace 0.1 B) (ho : OrthoRows B) (hm : Fintype.card J ≤ p)
    (hp : CenterAlt P (0.012*millBeta d) (millY 0.012 d/2))
    (hq : CenterAlt Q (0.012*millBeta d) (millY 0.012 d/2)) :
    let a := 0.012*millBeta d
    let n := Fintype.card I
    let α := millAlpha n p d
    let C := |millCross P Q B (millAxis0 I 0.1)|
    forecastPower (centerPair I P Q) (centerRead B) (millTarget B a 0.1) ≤
      (1-α)*signPower P Q B+α*millK p d+2*millW n d*C+
        (1/2+millK p d)*millL B a 0.1^2 := by
  have hu := h.shift.1.trans_le h.shift.2.1
  have ht : (0:ℝ) < 0.1 := by norm_num
  have he := (mill_small_y h.D).1
  have hk : (Fintype.card J:ℝ) ≤ p := by exact_mod_cast hm
  have hh : 2*((Fintype.card J+1)*(millY 0.012 d/2)) ≤ millK p d := by
    unfold millK
    linarith only [mul_le_mul_of_nonneg_right hk he]
  have hx : signPower P Q B ≤ millK p d := by
    have hq' := mill_joint_one ho (hs.available ho) hp hq (by positivity)
    have hz : 0 ≤ axisPower P Q B (residualRow B none) := forecastPower_nonneg _ _ _
    linarith only [hq',hz,hh,he]
  exact (mill_power_bound hs ho ht hu hp hq (by positivity) hh le_rfl).trans
    (mill_quadratic (forecastPower_nonneg _ _ _) hx (centerW_nonneg _ hu _) h.W_upper
      (abs_nonneg _) (millL_sq hs ho ht hu))

end
end V8.RealModel
