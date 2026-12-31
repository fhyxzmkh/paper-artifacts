import V8Math.OrderMajor
import V8Math.FixedSiteLimit

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Ranks
variable {n : ℕ}

structure Zone (n : ℕ) (ε t : ℝ) : Prop where
  sel : ε ∈ Ioc (0:ℝ) (1/2)
  site : FixedSite n ε t
  big : 128 ≤ t

namespace Zone
variable {ε t : ℝ} (z : Zone n ε t)
include z

theorem np : 0 < (n:ℝ) := z.site.budget_pos
theorem tp : 0 < t := z.site.1
theorem ap : 0 < radius ε := (radius_bounds z.sel.1 z.sel.2).1
theorem au : radius ε ≤ 0.55 := (radius_bounds z.sel.1 z.sel.2).2

theorem equation : 2*n*radius ε^2*normalizer ε*phi t = t^3 := by
  unfold normalizer
  have h := z.site.2
  unfold TailBridge.base at h
  linarith only [h]

theorem start : t^2 ≤ t^2/(2*radius ε^2) :=
  le_div_self (sq_nonneg _) (mul_pos (by norm_num) (sq_pos_of_pos z.ap))
    (by nlinarith [z.ap,z.au])

theorem k_low : t^2 ≤ (ranks t ε:ℝ) := z.start.trans (Nat.le_ceil _)

theorem k_upper : (ranks t ε:ℝ) ≤ t^2/(radius ε)^2 := by
  have hp := z.ap
  have h1 : 1 ≤ t^2/(2*radius ε^2) := (by nlinarith [z.big] : (1:ℝ) ≤ t^2).trans z.start
  have hk := (Nat.ceil_lt_add_one (show 0 ≤ t^2/(2*radius ε^2) by positivity)).le
  apply hk.trans
  rw [show t^2/radius ε^2 = 2*(t^2/(2*radius ε^2)) by ring]
  linarith

theorem tau_pos : 0 < cutoff t ε n := div_pos ((sq_pos_of_pos z.tp).trans_le z.k_low) z.np

theorem tau_high : cutoff t ε n ≤ 2*phi t/t := by
  have ha := z.ap
  have ht := z.tp
  have hn := z.np
  apply (div_le_div_of_nonneg_right z.k_upper hn.le).trans
  calc
    _ = 2*TailBridge.base ε*phi t/t := by
      field_simp
      linarith only [z.site.2]
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by norm_num) (base_unit z.sel).2) (phi_pos _).le) ht.le

theorem tau_small : cutoff t ε n ≤ 1/4 := by
  apply z.tau_high.trans
  rw [div_le_iff₀ z.tp]
  have hh := phi_anti_nonneg (le_refl 0) z.tp.le
  have hl : phi 0 ≤ 1 := by
    rw [phi_eq,zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,exp_zero,mul_one]
    exact show stdPeak ≤ 1 by linarith [peak_interval.2]
  linarith [z.big]

theorem cut : Cut n (ranks t ε) (cutoff t ε n) := by
  have hn := z.np
  have hk : 0 < (ranks t ε:ℝ) := (sq_pos_of_pos z.tp).trans_le z.k_low
  have hu : (ranks t ε:ℝ) ≤ n :=
    (div_le_one hn).mp (z.tau_small.trans (by norm_num))
  exact ⟨by exact_mod_cast hk,by exact_mod_cast hu,by unfold cutoff;field_simp⟩

theorem shift : offset t ε n ∈ Icc (-4/t^2) 0 :=
  (width_parameters (by linarith [z.big]) z.sel.1 z.sel.2
    (by exact_mod_cast z.np) z.equation).2

end Zone

end Ranks

end
end V8.RealModel
