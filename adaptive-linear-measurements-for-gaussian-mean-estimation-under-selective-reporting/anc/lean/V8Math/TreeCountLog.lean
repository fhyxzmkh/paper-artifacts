import V8Math.TreeCountScalar

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 630000

namespace V8.RealModel
noncomputable section
namespace Search

open TailBridge

theorem fixedSite_rescaled_log {n : ℕ} {ε t z e α : ℝ}
    (hs : FixedSite n ε t) (he : ε ∈ Ioc (0:ℝ) (1/2)) (he0 : 0 < e)
    (hα : 0 < α) (hα1 : α ≤ 1/8)
    (hN₁ : (α/2)*e ≤ n) (hN₂ : (n:ℝ) ≤ α*e)
    (hz : e*ε^2=exp (z^2/2)) :
    |t^2-z^2+6*log t| ≤ -2*log (α/32) := by
  let a := radius ε
  let b := 2*base ε*(a/ε)^2*stdPeak
  let v := b*((n:ℝ)/e)
  have ht := hs.1
  have hε := he.1
  have hA1 : 1/2 ≤ a/ε := (le_div_iff₀ hε).mpr
    (by linarith only [(radius_compare he).1])
  have hA2 : a/ε ≤ 2 := (div_le_iff₀ hε).mpr (radius_compare he).2
  have hBase := base_unit he
  have hPeakL : (1:ℝ)/4 ≤ stdPeak := by linarith [peak_interval.1]
  have hPeakU : stdPeak ≤ 1 := by linarith [peak_interval.2]
  have hAlo := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hA1 2
  have hAup := pow_le_pow_left₀ (by linarith only [hA1] : 0 ≤ a/ε) hA2 2
  have hBL : 1/16 ≤ b := by
    have hb1 := mul_le_mul hBase.1 hAlo (by positivity : 0 ≤ ((1:ℝ)/2)^2)
      (base_positive he).le
    have hb2 := mul_le_mul hb1 hPeakL (by norm_num : 0 ≤ (1/4:ℝ))
      (mul_nonneg (base_positive he).le (sq_nonneg (a/ε)))
    dsimp only [b]
    norm_num at hb2 ⊢
    linarith only [hb2]
  have hBU : b ≤ 8 := by
    have hb1 := mul_le_mul hBase.2 hAup (sq_nonneg _) (by norm_num : 0 ≤ (1:ℝ))
    have hb2 := mul_le_mul hb1 hPeakU ((by norm_num : (0:ℝ) ≤ 1/4).trans hPeakL)
      (by norm_num : 0 ≤ (1:ℝ)*(2:ℝ)^2)
    dsimp only [b]
    norm_num at hb2 ⊢
    linarith only [hb2]
  have hnL := (le_div_iff₀ he0).mpr hN₁
  have hnU := (div_le_iff₀ he0).mpr hN₂
  have hvL : α/32 ≤ v := by
    dsimp only [v]
    calc
      _ = (1/16)*(α/2) := by ring
      _ ≤ _ := mul_le_mul hBL hnL (by positivity) (by linarith only [hBL])
  have hvU : v ≤ 1 := by
    have h1 := mul_le_mul hBU hnU
      (div_nonneg (Nat.cast_nonneg n) he0.le) (by norm_num : 0 ≤ (8:ℝ))
    dsimp only [v]
    linarith only [h1,hα1]
  have hv : 0 < v := (by positivity : 0 < α/32).trans_le hvL
  have hEq : t^3*exp (t^2/2) = v*exp (z^2/2) := by
    rw [← hz]
    have hsite := hs.2
    rw [phi_eq,show -t^2/2 = -(t^2/2) by ring,exp_neg] at hsite
    have hEq₁ : 2*n*base ε*a^2*stdPeak = t^3*exp (t^2/2) := by
      apply (div_eq_iff (exp_pos (t^2/2)).ne').mp
      simpa only [a,stdPeak,div_eq_mul_inv,mul_assoc] using hsite
    rw [← hEq₁]
    dsimp only [v,b,a,stdPeak]
    field_simp
  have hLog := congrArg log hEq
  rw [log_mul (pow_ne_zero 3 ht.ne') (exp_pos _).ne',log_mul hv.ne' (exp_pos _).ne',
    log_pow,log_exp,log_exp] at hLog
  have hvLo := log_le_log (by positivity : 0 < α/32) hvL
  have hvHi := log_nonpos hv.le hvU
  exact abs_le.mpr ⟨by linarith only [hLog,hvLo],by linarith only [hLog,hvHi,hvLo]⟩

end Search
end
end V8.RealModel
