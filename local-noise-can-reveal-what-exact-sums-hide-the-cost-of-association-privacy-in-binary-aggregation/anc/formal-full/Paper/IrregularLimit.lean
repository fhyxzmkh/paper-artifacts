import Paper.Irregular

set_option autoImplicit false

open Filter Topology

namespace Paper

variable {n T : ℕ}

private theorem posteriorVarianceBound_nonneg (ε : ℝ) : 0 ≤ posteriorVarianceBound ε := by
  unfold posteriorVarianceBound
  positivity

private theorem one_sub_mul_le_pow_one_sub (m : ℕ) {z : ℝ} (hle : z ≤ 1) :
    1 - (m : ℝ) * z ≤ (1 - z) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, pow_succ]
    calc
      _ ≤ (1 - (m : ℝ) * z) * (1 - z) := by
        nlinarith only [mul_nonneg (Nat.cast_nonneg m) (sq_nonneg z)]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (sub_nonneg.2 hle)

theorem jointRisk_saturation_lower (Q : Channel T) {ε : ℝ} (hQ : PureLDP Q ε)
    (hn : 0 < n) (hT : 0 < T) (hTC : posteriorVarianceBound ε < (T : ℝ)) :
    (1 - Real.sqrt (2 * posteriorVarianceBound ε * ((n : ℝ) / T))) / 4 ≤ jointRisk n Q := by
  have hT' : 0 < (T : ℝ) := by exact_mod_cast hT
  have hz := one_sub_mul_le_pow_one_sub (2 * n)
    ((div_le_one hT').2 hTC.le)
  push_cast at hz
  have hsqrt : Real.sqrt (1 - (1 - posteriorVarianceBound ε / T) ^ (2 * n)) ≤
      Real.sqrt (2 * posteriorVarianceBound ε * ((n : ℝ) / T)) := by
    apply Real.sqrt_le_sqrt
    linarith only [hz, show
      (2 : ℝ) * n * (posteriorVarianceBound ε / (T : ℝ)) =
        2 * posteriorVarianceBound ε * ((n : ℝ) / T) by ring]
  have hlower := jointRisk_lower_of_pureLDP Q hQ hn hT hTC
  linarith only [hlower, hsqrt]

theorem jointRisk_tendsto_quarter_of_inverse_ratio_zero {n T : ℕ → ℕ}
    (Q : ∀ j, Channel (T j)) {ε : ℝ} (hQ : ∀ j, PureLDP (Q j) ε)
    (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop)
    (hRatio : Tendsto (fun j => (n j : ℝ) / (T j : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun j => jointRisk (n j) (Q j)) atTop (𝓝 (1 / 4 : ℝ)) := by
  have hnpos : ∀ᶠ j in atTop, 0 < n j := hn.eventually (eventually_gt_atTop 0)
  have hTpos : ∀ᶠ j in atTop, 0 < T j := hT.eventually (eventually_gt_atTop 0)
  have hTreal : Tendsto (fun j => (T j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hT
  have hlarge := hTreal.eventually (eventually_gt_atTop (posteriorVarianceBound ε))
  have hlo : ∀ᶠ j in atTop,
      (1 - Real.sqrt (2 * posteriorVarianceBound ε * ((n j : ℝ) / T j))) / 4
        ≤ jointRisk (n j) (Q j) := by
    filter_upwards [hnpos, hTpos, hlarge] with j hnj htj hCj
    exact jointRisk_saturation_lower (Q j) (hQ j) hnj htj hCj
  have hhi : ∀ᶠ j in atTop, jointRisk (n j) (Q j) ≤ 1 / 4 := by
    filter_upwards [hTpos] with j hj
    have : Nonempty (Fin (T j)) := ⟨⟨0, hj⟩⟩
    exact jointRisk_le_one_quarter (n j) (Q j)
  have hmul := (tendsto_const_nhds (x := 2 * posteriorVarianceBound ε)).mul hRatio
  have hsqrt := (Real.continuous_sqrt.tendsto _).comp hmul
  have hleft : Tendsto
      (fun j => (1 - Real.sqrt (2 * posteriorVarianceBound ε * ((n j : ℝ) / T j))) / 4)
      atTop (𝓝 (1 / 4 : ℝ)) := by
    simpa only [mul_zero, Real.sqrt_zero, sub_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub hsqrt |>.div_const 4
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hleft tendsto_const_nhds hlo hhi

private theorem exp_neg_twice_le_one_sub {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1 / 2) :
    Real.exp (-2 * z) ≤ 1 - z := by
  have hpos : 0 < 1 - z := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
  rw [Real.log_inv] at hlog
  have hdiv : (1 - z)⁻¹ - 1 ≤ 2 * z := by
    calc
      _ = z / (1 - z) := by rw [inv_eq_one_div]; field_simp; ring
      _ ≤ _ := (div_le_iff₀ hpos).2 (by
        nlinarith only [mul_nonneg hz (by linarith : 0 ≤ 1 - 2 * z)])
  calc
    _ ≤ Real.exp (Real.log (1 - z)) := Real.exp_le_exp.2 (by linarith only [hlog, hdiv])
    _ = _ := Real.exp_log hpos

theorem jointRisk_exp_lower_of_pureLDP (Q : Channel T) {ε : ℝ} (hQ : PureLDP Q ε)
    (hn : 0 < n) (hT : 0 < T) (hTC : 2 * posteriorVarianceBound ε < (T : ℝ)) :
    Real.exp (-4 * posteriorVarianceBound ε * ((n : ℝ) / T)) / 8 ≤ jointRisk n Q := by
  let z := posteriorVarianceBound ε / (T : ℝ)
  have hT' : 0 < (T : ℝ) := by exact_mod_cast hT
  have hC := posteriorVarianceBound_nonneg ε
  have hz : 0 ≤ z := div_nonneg hC hT'.le
  have hz' : z < 1 / 2 := by
    apply (div_lt_iff₀ hT').2
    linarith only [hTC]
  have hpow : Real.exp (-4 * posteriorVarianceBound ε * ((n : ℝ) / T)) ≤
      (1 - z) ^ (2 * n) := by
    have hp := pow_le_pow_left₀ (Real.exp_nonneg _) (exp_neg_twice_le_one_sub hz hz') (2 * n)
    rw [← Real.exp_natCast_mul] at hp
    have heq : ((2 * n : ℕ) : ℝ) * (-2 * z) =
        -4 * posteriorVarianceBound ε * ((n : ℝ) / T) := by
      dsimp [z]
      push_cast
      ring
    simpa only [heq] using hp
  let a := (1 - z) ^ (2 * n)
  have ha : a ≤ 1 := by
    change (1 - z) ^ (2 * n) ≤ 1
    exact pow_le_one₀ (by linarith only [hz']) (by linarith only [hz])
  have hsqrt : Real.sqrt (1 - a) ≤ 1 - a / 2 := by
    have hl : 0 ≤ 1 - a / 2 := by linarith
    rw [← Real.sqrt_sq hl]
    apply Real.sqrt_le_sqrt
    nlinarith only [sq_nonneg a]
  have hRisk := jointRisk_lower_of_pureLDP Q hQ hn hT (by linarith only [hTC, hC])
  change (1 - Real.sqrt (1 - a)) / 4 ≤ jointRisk n Q at hRisk
  change Real.exp (-4 * posteriorVarianceBound ε * ((n : ℝ) / T)) ≤ a at hpow
  linarith only [hRisk, hsqrt, hpow]

theorem ratio_tendsto_zero_of_jointRisk_tendsto_zero {n T : ℕ → ℕ}
    (Q : ∀ j, Channel (T j)) {ε : ℝ} (hQ : ∀ j, PureLDP (Q j) ε)
    (hn : Tendsto n atTop atTop)
    (hRisk : Tendsto (fun j => jointRisk (n j) (Q j)) atTop (𝓝 0)) :
    Tendsto (fun j => (T j : ℝ) / (n j : ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro η hη
  let C := posteriorVarianceBound ε
  have hC : 0 ≤ C := posteriorVarianceBound_nonneg ε
  have hnreal : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hnj := hnreal.eventually (eventually_gt_atTop (2 * C / η))
  have hr := Metric.tendsto_nhds.1 hRisk (Real.exp (-4 * C * (1 / η)) / 8)
    (div_pos (Real.exp_pos _) (by norm_num))
  filter_upwards [hnj, hr] with j hnj hrj
  have hnjpos : 0 < (n j : ℝ) := (div_nonneg (mul_nonneg (by norm_num) hC) hη.le).trans_lt hnj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hnjpos.le)]
  by_contra! hratio
  have htj : 2 * C < (T j : ℝ) := by
    have hm := mul_lt_mul_of_pos_right hnj hη
    rw [div_mul_cancel₀ _ hη.ne'] at hm
    apply hm.trans_le
    rw [mul_comm (n j : ℝ) η]
    exact (le_div_iff₀ hnjpos).1 hratio
  have htjpos : 0 < (T j : ℝ) := (mul_nonneg (by norm_num) hC).trans_lt htj
  have hInv : (n j : ℝ) / T j ≤ 1 / η := by
    apply (div_le_iff₀ htjpos).2
    rw [one_div_mul_eq_div]
    apply (le_div_iff₀ hη).2
    rw [mul_comm]
    exact (le_div_iff₀ hnjpos).1 hratio
  have hx := (div_le_div_of_nonneg_right (Real.exp_le_exp.2
    (mul_le_mul_of_nonpos_left hInv (by linarith only [hC] : -4 * C ≤ 0))) (by norm_num : (0 : ℝ) ≤ 8))
  have hbound := jointRisk_exp_lower_of_pureLDP (Q j) (hQ j) (by exact_mod_cast hnjpos)
    (by exact_mod_cast htjpos) htj
  rw [Real.dist_eq, sub_zero] at hrj
  exact (not_le_of_gt ((le_abs_self _).trans_lt hrj)) (hx.trans hbound)

end Paper
