import V8Math.GaussianPolynomial
import V8Math.Quantile

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def tailOdds (x : ℝ) := log (Q (-x)) - log (Q x)

theorem odds_deriv (x : ℝ) : HasDerivAt tailOdds (H (-x)+H x) x := by
  have h := (score_deriv 0 x).add (dlevel 0 x)
  simp only [zero_sub] at h
  convert h.sub_const (log (Q 0)) using 1
  ext t
  simp only [tailOdds,Pi.add_apply,score,zero_sub,level]
  ring

theorem odds_slope (x : ℝ) : 3/4 ≤ H (-x)+H x := by
  have hp : 3/4 ≤ H 0 := by
    have he := standardG_tail_symmetry 0
    rw [neg_zero] at he
    rw [H,show Q 0 = 1/2 by linarith,show phi 0 = stdPeak by simp [phi_eq,stdPeak]]
    linarith [peak_interval.1]
  rcases le_total 0 x with hx|hx
  · linarith [H_mono hx,H_pos (-x)]
  · linarith [H_mono (neg_nonneg.mpr hx),H_pos x]

theorem odds_distance (x y : ℝ) : 3/4*|x-y| ≤ |tailOdds x-tailOdds y| := by
  have hm : Monotone (fun t => tailOdds t-3/4*t) := by
    apply monotone_of_hasDerivAt_nonneg (fun t => (odds_deriv t).sub
      ((hasDerivAt_id' t).const_mul (3/4)))
    intro t
    change 0 ≤ H (-t)+H t-3/4*1
    linarith [odds_slope t]
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [hm h,le_abs_self (tailOdds x-tailOdds y)]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [hm h,neg_le_abs (tailOdds x-tailOdds y)]

theorem log_band_window {u w ε : ℝ} (he : ε ∈ Icc (0:ℝ) (1/2))
    (hu : 0 < u) (hw : 0 < w) (h : u ∈ Icc ((1-ε)*w) ((1+ε)*w)) :
    log u-log w ∈ Icc (-(2*ε)) ε := by
  rw [← log_div hu.ne' hw.ne']
  have hl := (le_div_iff₀ hw).mpr h.1
  have hh := (div_le_iff₀ hw).mpr h.2
  have hl' : 0 < 1-ε := by linarith [he.2]
  have hb := log_le_sub_one_of_pos (inv_pos.mpr hl')
  rw [log_inv] at hb
  have ht : (1-ε)⁻¹ ≤ 1+2*ε :=
    (inv_le_iff_one_le_mul₀ hl').mpr (by nlinarith [he.1,he.2])
  exact ⟨by linarith [log_le_log hl' hl],by linarith [log_le_sub_one_of_pos (div_pos hu hw)]⟩

theorem tail_band_distance {z y ε : ℝ} (he : ε ∈ Icc (0:ℝ) (1/2))
    (hp : Q z ∈ Icc ((1-ε)*Q y) ((1+ε)*Q y))
    (hm : Q (-z) ∈ Icc ((1-ε)*Q (-y)) ((1+ε)*Q (-y))) : |y-z| ≤ 4*ε := by
  obtain ⟨a,b⟩ := log_band_window he (Q_pos _) (Q_pos _) hp
  obtain ⟨c,d⟩ := log_band_window he (Q_pos _) (Q_pos _) hm
  have ht : |tailOdds y-tailOdds z| ≤ 3*ε := by
    unfold tailOdds
    rw [abs_le]
    constructor <;> linarith
  linarith [odds_distance y z]

end
end V8.RealModel
