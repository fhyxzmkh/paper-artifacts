import V8Math.SignedRanges

open Real Set
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel
noncomputable section

theorem signed_risk_tradeoff {β A V y q a₀ a₁ L v₀ v₁ : ℝ}
    (hβ : β ∈ Icc (0:ℝ) 1) (hy : 0 ≤ y) (hq : 0 ≤ q) (hqv : 0 ≤ q*v₁)
    (ha₁ : 0 ≤ a₁)
    (hmL : -a₁ ≤ A) (hmU : A ≤ -a₀+L*(1-β)) (hv : V ≤ v₀+v₁*(1-β))
    (hL : 0.15 ≤ 1-y*L) (hpos : q*v₁ ≤ 0.30*(1-y*a₀)-0.15^2)
    (hneg : y^2*a₁^2+q*v₁ ≤ (1-y*a₀)^2) :
    (β+y*A)^2+q*V ≤ (1-y*a₀)^2+q*v₀ := by
  let δ := 1-β
  let F := 1-y*a₀
  let Z := β+y*A
  have hδ : 0 ≤ δ := sub_nonneg.mpr hβ.2
  have hδ' : δ ≤ 1 := by dsimp [δ]; linarith only [hβ.1]
  have hv' : q*V ≤ q*v₀+(q*v₁)*δ := by
    have h := mul_le_mul_of_nonneg_left hv hq
    dsimp only [δ]
    linarith only [h]
  have hZ : Z ≤ F-0.15*δ := by
    have h := mul_le_mul_of_nonneg_left hmU hy
    have h' := mul_le_mul_of_nonneg_right hL hδ
    dsimp only [Z,F,δ] at *
    linarith only [h,h']
  change Z^2+q*V ≤ F^2+q*v₀
  by_cases hz : 0 ≤ Z
  · have h₁ := (sq_le_sq₀ hz (hz.trans hZ)).mpr hZ
    have h₂ := mul_le_of_le_one_right hδ hδ'
    have h₃ := mul_le_mul_of_nonneg_right hpos hδ
    have h₄ : Z^2 ≤ F^2-(q*v₁)*δ := by
      change q*v₁ ≤ 0.30*F-0.15^2 at hpos
      change q*v₁*δ ≤ (0.30*F-0.15^2)*δ at h₃
      nlinarith only [h₁,h₂,h₃]
    linarith only [h₄,hv']
  · have hZ' : -Z ≤ y*a₁ := by
      have hl := mul_le_mul_of_nonneg_left hmL hy
      dsimp only [Z]
      linarith only [hl,hβ.1]
    have h₁ := (sq_le_sq₀ (neg_nonneg.mpr (le_of_not_ge hz))
        (mul_nonneg hy ha₁)).mpr hZ'
    rw [neg_sq,mul_pow] at h₁
    have h₂ := mul_le_of_le_one_right hqv hδ'
    exact (add_le_add h₁ (hv'.trans (add_le_add le_rfl h₂))).trans
      (by dsimp only [F]; linarith only [hneg])

theorem signed_two_risk_tradeoff {β A V y q : ℝ} (hβ : β ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 0.8)
    (hA₀ : -0.70 ≤ A) (hA₁ : A ≤ -0.1929+0.81*(1-β)) (hV : V ≤ 0.195+0.16*(1-β)) :
    (β+y*A)^2+q*V ≤ (1-0.1929*y)^2+0.195*q := by
  have hL : 0.15 ≤ 1-y*0.81 := by linarith only [hy.2]
  have hpos : q*0.16 ≤ 0.30*(1-y*0.1929)-0.15^2 := by linarith only [hy.2,hq.2]
  have hy2 : y^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hy.1 hy.2 2
  have hF : (0.8071:ℝ)^2 ≤ (1-y*0.1929)^2 := by
    apply pow_le_pow_left₀ (by norm_num)
    linarith only [hy.2]
  have hneg : y^2*0.70^2+q*0.16 ≤ (1-y*0.1929)^2 := by
    linarith only [hy2,hq.2,hF]
  convert signed_risk_tradeoff hβ hy.1 hq.1 (mul_nonneg hq.1 (by norm_num)) (by norm_num)
    hA₀ hA₁ hV hL hpos hneg using 1
  ring

theorem signed_four_risk_tradeoff {β A V q : ℝ} (hβ : β ∈ Icc (0:ℝ) 1)
    (hq : q ∈ Icc (0:ℝ) ((1.25:ℝ)^2/6))
    (hA₀ : -0.64 ≤ A) (hA₁ : A ≤ -0.0826+0.41*(1-β)) (hV : V ≤ 0.084+0.31*(1-β)) :
    (β+1.25*A)^2+q*V ≤ (1-0.0826*1.25)^2+0.084*q := by
  have hpos : q*0.31 ≤ 0.30*(1-1.25*0.0826)-0.15^2 := by linarith only [hq.2]
  have hneg : (1.25:ℝ)^2*0.64^2+q*0.31 ≤ (1-1.25*0.0826)^2 := by linarith only [hq.2]
  convert signed_risk_tradeoff hβ (by norm_num : 0 ≤ (1.25:ℝ)) hq.1
    (mul_nonneg hq.1 (by norm_num)) (by norm_num) hA₀ hA₁ hV (by norm_num)
    hpos hneg using 1
  ring

end
end V8.RealModel
