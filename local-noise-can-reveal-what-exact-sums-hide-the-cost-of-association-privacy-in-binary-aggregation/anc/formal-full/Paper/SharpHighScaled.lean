import Paper.SharpHighScalar

set_option autoImplicit false

namespace Paper

variable {n T : ℕ}

theorem localized_scaled_risk_lower (hn : 0 < n) (hT : 0 < T)
    {m H ρ e K b R : ℝ} (hH : 0 < H) (hρ : 0 < ρ) (hm : 0 ≤ m)
    (hK : 0 ≤ K) (hb₁ : b < 1)
    (hGain : (T : ℝ)*m^2 ≤ K)
    (hB : (m*(H * Real.sqrt ((T : ℝ)/n)))^2 ≤ b)
    (hLower : let a := H * Real.sqrt ((T : ℝ)/n)
      0 < a → m*a < 1 →
        ((n*m^2/(1-m^2*a^2)+Real.pi^2/a^2)⁻¹ - ((1+ρ⁻¹)/(n : ℝ)+8*a^2*e)) /
          (4*(1+ρ)) ≤ R) :
    ((K/(1-b)+Real.pi^2/H^2)⁻¹ - ((1+ρ⁻¹)/(T : ℝ)+8*H^2*e))/(4*(1+ρ)) ≤
      ((n : ℝ)/T)*R := by
  let w := (T : ℝ)/n
  let a := H * Real.sqrt w
  let I := (n : ℝ)*m^2/(1-m^2*a^2)+Real.pi^2/a^2
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have htr : 0 < (T : ℝ) := by exact_mod_cast hT
  have hw : 0 < w := div_pos htr hnr
  have ha : 0 < a := mul_pos hH (Real.sqrt_pos.2 hw)
  have ha₂ : a^2 = H^2*w := by rw [show a = H * Real.sqrt w from rfl, mul_pow, Real.sq_sqrt hw.le]
  have hma : m*a < 1 := by
    have h := hB.trans_lt hb₁
    change (m*a)^2 < 1 at h
    exact (sq_lt_sq₀ (mul_nonneg hm ha.le) (by norm_num : (0 : ℝ) ≤ 1)).mp (by simpa using h)
  have hma₂ : m^2*a^2 ≤ b := by rw [← mul_pow]; exact hB
  have hden : 0 < 1-m^2*a^2 := by linarith
  have hId : 0 < I := by unfold I; positivity
  have hmul : w*I ≤ K/(1-b)+Real.pi^2/H^2 := by
    unfold I
    rw [mul_add]
    have e₁ : w*((n : ℝ)*m^2/(1-m^2*a^2)) = ((T : ℝ)*m^2)/(1-m^2*a^2) := by
      unfold w
      field_simp
    have e₂ : w*(Real.pi^2/a^2) = Real.pi^2/H^2 := by
      rw [ha₂]
      field_simp
    rw [e₁,e₂]
    refine add_le_add ?_ le_rfl
    exact (div_le_div_of_nonneg_right hGain hden.le).trans
      (div_le_div_of_nonneg_left hK (by linarith) (by linarith))
  have hInv := inv_anti₀ (mul_pos hw hId) hmul
  have hF := hLower ha hma
  have hcoeff : 0 ≤ (n : ℝ)/T := (div_pos hnr htr).le
  have hL : 0 ≤ 4*(1+ρ) := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hF hcoeff)
  calc
    _ ≤ ((w*I)⁻¹-((1+ρ⁻¹)/(T : ℝ)+8*H^2*e))/(4*(1+ρ)) :=
      div_le_div_of_nonneg_right (sub_le_sub_right hInv _) hL
    _ = _ := by
      change ((w*I)⁻¹-((1+ρ⁻¹)/(T : ℝ)+8*H^2*e))/(4*(1+ρ)) =
        ((n : ℝ)/T)*((I⁻¹-((1+ρ⁻¹)/(n : ℝ)+8*a^2*e))/(4*(1+ρ)))
      rw [ha₂, mul_inv_rev]
      unfold w
      field_simp

theorem localized_scaled_jointRisk_lower (Q : Channel T) (t : Fin T) (hn : 0 < n) (hT : 0 < T)
    {m H ρ e K b : ℝ} (hH : 0 < H) (hρ : 0 < ρ) (hm : 0 ≤ m)
    (he : 0 ≤ e) (hK : 0 ≤ K) (_hb : 0 ≤ b) (hb₁ : b < 1)
    (hGain : (T : ℝ)*m^2 ≤ K)
    (hA : H * Real.sqrt ((T : ℝ)/n) ≤ 1)
    (hB : (m*(H * Real.sqrt ((T : ℝ)/n)))^2 ≤ b)
    (hcomp : ∀ θ ∈ Set.Icc (-(H*Real.sqrt ((T : ℝ)/n))) (H*Real.sqrt ((T : ℝ)/n)),
      TV (tiltedRelease Q n t θ) (idealHardCoordinateMass Q t (θ*m)) ≤ e) :
    ((K/(1-b)+Real.pi^2/H^2)⁻¹ - ((1+ρ⁻¹)/(T : ℝ)+8*H^2*e))/(4*(1+ρ)) ≤
      ((n : ℝ)/T)*jointRisk n Q := by
  exact localized_scaled_risk_lower hn hT hH hρ hm hK hb₁ hGain hB
    (fun ha hma => localized_jointRisk_lower Q t hn ha hA hρ hm hma he hcomp)

theorem localized_scaled_coordinateRisk_lower (Q : Channel T) (t : Fin T)
    (hn : 0 < n) (hT : 0 < T) {μ : Fin T → ℝ} (hcal : Calibrated Q μ)
    {H ρ K b : ℝ} (hH : 0 < H) (hρ : 0 < ρ) (hK : 0 ≤ K) (hb₁ : b < 1)
    (hGain : (T : ℝ)*(μ t)^2 ≤ K) (hA : H*Real.sqrt ((T : ℝ)/n) ≤ 1)
    (hB : (μ t*(H*Real.sqrt ((T : ℝ)/n)))^2 ≤ b) :
    ((K/(1-b)+Real.pi^2/H^2)⁻¹ - (1+ρ⁻¹)/(T : ℝ))/(4*(1+ρ)) ≤
      ((n : ℝ)/T)*coordinateRisk n Q := by
  have hLower := localized_scaled_risk_lower (e := 0) hn hT hH hρ (hcal t).1.le hK hb₁ hGain hB
    (fun ha hma => by
      simpa only [mul_zero,add_zero] using localized_coordinateRisk_lower Q t hn hcal ha hA hρ hma)
  simpa only [mul_zero,add_zero] using hLower

end Paper
