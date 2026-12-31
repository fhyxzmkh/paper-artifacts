import V8Math.SignedRiskScalar
import V8Math.SignedMomentNumbers

open Real Set
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace V8.RealModel
noncomputable section

theorem signed_pilot_factor_majorant {n k : ℕ} {ε c y c₀ y₀ : ℝ}
    (hn : 0 < n) (hk : (2000:ℕ) ≤ k) (he : ε ∈ Ioc (0:ℝ) 0.015)
    (hc : c ∈ Icc (0:ℝ) c₀) (hy : y ∈ Icc (0:ℝ) y₀) :
    ((1+ε)/(capBiasUnit^2*(n:ℝ)*ε^2))*((1+0.014*c*y)^2+0.21*c^2*y^2/k) ≤
      ((1.015/0.6366)*((1+0.014*c₀*y₀)^2+0.21*c₀^2*y₀^2/2000))/((n:ℝ)*ε^2) := by
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hkr : (2000:ℝ) ≤ k := by exact_mod_cast hk
  have hε := he.1
  have hs : 0 < (n:ℝ)*ε^2 := by positivity
  have hb : 0.6366 ≤ capBiasUnit^2 := by linarith only [biasUnit_bounds.1]
  have hbc : 0 < capBiasUnit^2 := by have := biasUnit_pos; positivity
  have hA : (1+ε)/capBiasUnit^2 ≤ 1.015/0.6366 := by
    exact (div_le_div_of_nonneg_right (by linarith only [he.2]) hbc.le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hb)
  have hc' := hc.1.trans hc.2
  have hy' := hy.1.trans hy.2
  have hc0 := hc.1
  have hc1 := hc.2
  have hy0 := hy.1
  have hy1 := hy.2
  have hk0 : 0 < (k:ℝ) := by linarith only [hkr]
  have hB : (1+0.014*c*y)^2+0.21*c^2*y^2/k ≤
      (1+0.014*c₀*y₀)^2+0.21*c₀^2*y₀^2/2000 := by
    gcongr
  have h := mul_le_mul hA hB (by positivity : 0 ≤ (1+0.014*c*y)^2+0.21*c^2*y^2/k)
    (by norm_num : (0:ℝ) ≤ 1.015/0.6366)
  refine (le_of_eq ?_).trans (div_le_div_of_nonneg_right h hs.le)
  field_simp

theorem signed_pilot_factor_two {n k : ℕ} {ε y : ℝ}
    (hn : 0 < n) (hk : (2000:ℕ) ≤ k) (he : ε ∈ Ioc (0:ℝ) 0.015)
    (hy : y ∈ Icc (0:ℝ) 1) :
    let c := capBiasUnit*√(2:ℝ)
    ((1+ε)/(capBiasUnit^2*(n:ℝ)*ε^2))*((1+0.014*c*y)^2+0.21*c^2*y^2/k) ≤ 1.66/((n:ℝ)*ε^2) := by
  intro c
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  have h₀ := he.1
  have hc : c ∈ Icc (0:ℝ) 1.13 := ⟨mul_nonneg biasUnit_pos.le (Real.sqrt_nonneg _),signed_c_two_numeric⟩
  exact (signed_pilot_factor_majorant hn hk he hc hy).trans
     (div_le_div_of_nonneg_right (by norm_num) (by positivity))

theorem signed_pilot_factor_four {n k : ℕ} {ε : ℝ}
    (hn : 0 < n) (hk : (2000:ℕ) ≤ k) (he : ε ∈ Ioc (0:ℝ) 0.015) :
    let c := capBiasUnit*√(4:ℝ)
    ((1+ε)/(capBiasUnit^2*(n:ℝ)*ε^2))*((1+0.014*c*1.25)^2+0.21*c^2*1.25^2/k) ≤
      1.70/((n:ℝ)*ε^2) := by
  intro c
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  have h₀ := he.1
  have hc : c ∈ Icc (0:ℝ) 1.596 := ⟨mul_nonneg biasUnit_pos.le (Real.sqrt_nonneg _),signed_c_four_numeric⟩
  exact (signed_pilot_factor_majorant hn hk he hc
    (show (1.25:ℝ) ∈ Icc (0:ℝ) 1.25 by constructor <;> norm_num)).trans
      (div_le_div_of_nonneg_right (by norm_num) (by positivity))

theorem signed_abort_exp_numeric : (1.01:ℝ)*Real.exp (-14) < 0.000001 := by
  have he : (2.718:ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have h := pow_lt_pow_left₀ he (by norm_num) (by norm_num : (14:ℕ) ≠ 0)
  rw [← Real.exp_natCast_mul] at h
  norm_num at h
  rw [Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _)]
  linarith only [h]

theorem signed_abort_numeric {n : ℕ} {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) 0.015)
    (hn : 194 ≤ (n:ℝ)*ε^2) :
    Real.exp (-14)*(capSquare ε+(1+ε)/(n:ℝ)) ≤ capSquare ε*0.000001 := by
  have hε := he.1
  have hn₀ : 0 < (n:ℝ) := by
    apply pos_of_mul_pos_left (show 0 < (n:ℝ)*ε^2 by linarith) (sq_nonneg ε)
  have hb : 0.6366 ≤ capBiasUnit^2 := by linarith only [biasUnit_bounds.1]
  have hs : 0 ≤ capSquare ε := by unfold capSquare; positivity
  have hsmall : (1+ε)/(n:ℝ) ≤ 0.01*capSquare ε := by
    apply (div_le_iff₀ hn₀).mpr
    unfold capSquare
    have h := mul_le_mul (show (0.6366:ℝ) ≤ capBiasUnit^2 from hb) hn
      (by norm_num : (0:ℝ) ≤ 194) (sq_nonneg capBiasUnit)
    nlinarith only [h,he.2]
  calc
    _ ≤ Real.exp (-14)*(capSquare ε+0.01*capSquare ε) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hsmall) (Real.exp_pos _).le
    _ = capSquare ε*(1.01*Real.exp (-14)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left signed_abort_exp_numeric.le hs

theorem signed_y_domain {lam : ℝ} (hl : 0 < lam) :
    let y := min (0.8*lam) 1
    y ∈ Icc (0:ℝ) 1 ∧ y^2/lam ∈ Icc (0:ℝ) 0.8 := by
  intro y
  have h₀ : 0 ≤ y := le_min (by positivity) (by norm_num)
  have h₁ : y ≤ 1 := min_le_right _ _
  have h₂ : y^2 ≤ y := by simpa only [sq,mul_one] using mul_le_of_le_one_right h₀ h₁
  exact ⟨⟨h₀,h₁⟩,⟨by positivity,(div_le_iff₀ hl).mpr (h₂.trans (min_le_left _ _))⟩⟩

end
end V8.RealModel
