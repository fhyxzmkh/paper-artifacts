import V8Math.FixedSite
import V8Math.SpreadRatio

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open TailBridge

variable {m : ℕ} {ε u t : ℝ}

theorem FixedSite.budget_pos (hs : FixedSite m ε t) : 0 < (m:ℝ) := by
  have h := hs.2
  by_contra! hm
  have hz : (m:ℝ) = 0 := le_antisymm hm (by positivity)
  rw [hz,mul_zero,zero_mul,zero_mul,zero_mul] at h
  exact (pow_pos hs.1 3).ne h

theorem FixedSite.star_identity (hs : FixedSite m ε t) (he : ε ∈ Ioc (0:ℝ) (1/2)) (hu : 0 < u) :
    (m/starBudget ε u)*(u/t)^3*exp ((u^2-t^2)/2-1) = 1 := by
  have ht := hs.1
  have ha := star_positive he hu
  have hh : (m/starBudget ε u)*(starBudget ε u*leading ε t) = 2/t^2 := by
    rw [← mul_assoc,div_mul_cancel₀ _ ha.ne',mul_comm,hs.info]
  rw [star_lead he] at hh
  field_simp at hh ⊢
  linarith only [hh]

theorem FixedSite.star_log (hs : FixedSite m ε t) (he : ε ∈ Ioc (0:ℝ) (1/2)) (hu : 0 < u) :
    t^2-u^2 = 2*log (m/starBudget ε u)-2+6*log (u/t) := by
  have ht := hs.1
  have ha := star_positive he hu
  have hm := hs.budget_pos
  have h := congrArg Real.log (hs.star_identity he hu)
  rw [log_mul (by positivity) (exp_pos _).ne',log_mul (by positivity) (by positivity),log_pow,
    log_exp,log_one] at h
  push_cast at h
  linarith

theorem FixedSite.star_bound (hs : FixedSite m ε t) (he : ε ∈ Ioc (0:ℝ) (1/2)) (hu : 0 < u) :
    |t^2-u^2| ≤ |2*log (m/starBudget ε u)-2| := by
  have ht := hs.1
  have h := hs.star_log he hu
  rcases le_total t u with htu|htu
  · rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ ht.le htu 2))]
    have hh := log_nonneg ((one_le_div ht).mpr htu)
    linarith only [h,hh,neg_le_abs (2*log (m/starBudget ε u)-2)]
  rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hu.le htu 2))]
  have hh := log_nonpos (div_nonneg hu.le ht.le) ((div_le_one ht).mpr htu)
  linarith only [h,hh,le_abs_self (2*log (m/starBudget ε u)-2)]

end
end V8.RealModel
