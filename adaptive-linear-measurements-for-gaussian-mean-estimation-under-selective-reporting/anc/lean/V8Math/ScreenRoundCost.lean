import V8Math.ScreenGridCutShape

open Set
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace V8.RealModel.ScreenGrid
noncomputable section

def oneCutRoundingCost (ρ k gap mass : ℝ) :=
  (1+ρ)*gap*mass^2/(2*k)+ρ*(gap*mass/k)^2/4

theorem oneCutRoundingCost_le {ρ k gap mass cap : ℝ}
    (hρ : 0 ≤ ρ) (hk : 0 < k) (hgap : gap ∈ Icc 0 8)
    (hcap : gap*mass^2 ≤ cap) (hsmall : ρ*(1+4/k) ≤ 1/100) :
    oneCutRoundingCost ρ k gap mass ≤ (101/100)*cap/(2*k) := by
  have hx := mul_le_mul_of_nonneg_left hgap.2
    (mul_nonneg hρ (mul_nonneg hgap.1 (sq_nonneg mass)))
  have hsq : ρ*(gap*mass/k)^2/4 ≤ (ρ*(4/k))*gap*mass^2/(2*k) := by
    have hkk : 0 < 4*k^2 := by positivity
    calc
      _ = (ρ*(gap*mass^2)*gap)/(4*k^2) := by field_simp [hk.ne']
      _ ≤ (ρ*(gap*mass^2)*8)/(4*k^2) := div_le_div_of_nonneg_right hx hkk.le
      _ = _ := by
        field_simp [hk.ne']
        ring
  unfold oneCutRoundingCost
  calc
    _ ≤ (1+ρ)*gap*mass^2/(2*k)+(ρ*(4/k))*gap*mass^2/(2*k) := add_le_add_right hsq _
    _ = ((1+ρ*(1+4/k))* (gap*mass^2))/(2*k) := by ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul (by linarith only [hsmall]) hcap (mul_nonneg hgap.1 (sq_nonneg _)) (by norm_num)

theorem twoRoundedCuts_risk_bound {a b c ρ k gap₁ gap₂ mass₁ mass₂ cap : ℝ}
    (hρ : 0 ≤ ρ) (hk : 0 < k) (hgap₁ : gap₁ ∈ Icc 0 8) (hgap₂ : gap₂ ∈ Icc 0 8)
    (hcap₁ : gap₁*mass₁^2 ≤ cap) (hcap₂ : gap₂*mass₂^2 ≤ cap)
    (hsmall : ρ*(1+4/k) ≤ 1/100)
    (h₁ : a ≤ b+oneCutRoundingCost ρ k gap₁ mass₁)
    (h₂ : b ≤ c+oneCutRoundingCost ρ k gap₂ mass₂) :
    a ≤ c+(101/100)*cap/k := by
  have e₁ := oneCutRoundingCost_le hρ hk hgap₁ hcap₁ hsmall
  have e₂ := oneCutRoundingCost_le hρ hk hgap₂ hcap₂ hsmall
  rw [show (101/100:ℝ)*cap/k = 2*((101/100)*cap/(2*k)) by ring]
  linarith only [h₁,h₂,e₁,e₂]

end
end V8.RealModel.ScreenGrid
