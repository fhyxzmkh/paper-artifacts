import Paper.ExactTableRisk

set_option autoImplicit false

namespace Paper

open ScalarRisk

private theorem squareSampleGainCeiling_le {T : ℕ} (hT : 128 ≤ T) :
    4/(2*(T : ℝ)) ≤ 1/64 := by
  have hT' : (128 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hpos : 0 < 2*(T : ℝ) := by positivity
  apply (div_le_iff₀ hpos).mpr
  linarith only [hT']

theorem squareSample_count_information_lt {T : ℕ} (hT : 128 ≤ T) :
    ((T^2 : ℕ) : ℝ)*(4/(2*(T : ℝ)))^2/(1-(4/(2*(T : ℝ)))^2) < 401/100 := by
  have hT' : (128 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have ht : 0 < (T : ℝ) := (by norm_num : (0 : ℝ) < 128).trans_le hT'
  let u : ℝ := 4/(2*(T : ℝ))
  have hu : 0 ≤ u := by unfold u; positivity
  have hU : u^2 ≤ (1/64 : ℝ)^2 := pow_le_pow_left₀ hu (squareSampleGainCeiling_le hT) 2
  have hden : 0 < 1-u^2 := by norm_num at hU; linarith only [hU]
  have hn : ((T^2 : ℕ) : ℝ)*u^2 = 4 := by
    unfold u
    push_cast
    field_simp [ht.ne']
    ring
  change ((T^2 : ℕ) : ℝ)*u^2/(1-u^2) < 401/100
  rw [hn]
  apply (div_lt_iff₀ hden).mpr
  norm_num at hU
  linarith only [hU]

theorem squareSample_cosine_information_lt {T : ℕ} (hT : 128 ≤ T) :
    ((T^2 : ℕ) : ℝ)*(4/(2*(T : ℝ)))^2/(1-(4/(2*(T : ℝ)))^2)+Real.pi^2 < 1401/100 := by
  have hπ : Real.pi ≤ 355/113 := Real.pi_lt_d20.le.trans (by norm_num)
  have hπ₂ := (pow_le_pow_left₀ Real.pi_pos.le hπ 2).trans_lt (by norm_num : (355/113 : ℝ)^2 < 10)
  exact (add_lt_add (squareSample_count_information_lt hT) hπ₂).trans_eq (by norm_num)

theorem squareSample_D_zero_scalar_risk_floor {T : ℕ} (hT : 128 ≤ T) :
    ((267/1000 : ℝ)-1/(T : ℝ))^2/4 ≤ Rn (T^2) (equalGain 4 T) := by
  have hT₀ : 0 < T := by omega
  have ht128 : (128 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have ht : 0 < (T : ℝ) := by exact_mod_cast hT₀
  have hu : 4/(2*(T : ℝ)) < 1 := (squareSampleGainCeiling_le hT).trans_lt (by norm_num)
  have hrecip : (1 : ℝ)/(T : ℝ) ≤ 1/128 :=
    one_div_le_one_div_of_le (by norm_num) ht128
  have hside : 0 ≤ (267/1000 : ℝ)-1/(T : ℝ) := by linarith only [hrecip]
  apply pureRiskFloor_of_linearCeiling (n := T^2) (T := T) (ε := 4) (r := 267/1000) (s := (T : ℝ))
    (pow_pos hT₀ 2) hT₀ (by norm_num) hu (by norm_num) ht (by rw [Nat.cast_pow])
  · have h := add_lt_add (squareSample_count_information_lt hT) (by norm_num : (355/113 : ℝ)^2 < 10)
    exact (mul_le_mul_of_nonneg_left h.le (by norm_num : 0 ≤ (267/1000 : ℝ)^2)).trans (by norm_num)
  · rw [max_eq_right hside]
    ring_nf
    exact le_rfl

/-- The C.1 exact-hiding comparison applies to every calibrated pure-LDP
channel at all square sample sizes with at least 128 columns. -/
theorem squareSample_D_zero_risk_floor {T : ℕ} (hT : 128 ≤ T) {Q : Channel T}
    {μ : Fin T → ℝ} (hCal : Calibrated Q μ) (hPriv : PureLDP Q 4)
    (hD : D Q (T^2) = 0) :
    ((267/1000 : ℝ)-1/(T : ℝ))^2/4 ≤ jointRisk (T^2) Q ∧
      ((267/1000 : ℝ)-1/(T : ℝ))^2/4 ≤ coordinateRisk (T^2) Q := by
  have hT₀ : 0 < T := by omega
  have hn : 2 ≤ T^2 :=
    (by decide : 2 ≤ (128 : ℕ)^2).trans (pow_le_pow_left₀ (by decide) hT 2)
  have hε : 0 < (4 : ℝ) := by norm_num
  have hBest := (proposition8_optimal_equalGain hε hT₀ hn hCal hPriv hD).1
  rw [(equalGainMask_risk hε hT₀).1] at hBest
  have h := (squareSample_D_zero_scalar_risk_floor hT).trans hBest
  let _ : Nonempty (Fin T) := ⟨⟨0,hT₀⟩⟩
  exact ⟨h,h.trans (jointRisk_le_coordinateRisk (T^2) Q)⟩

end Paper


