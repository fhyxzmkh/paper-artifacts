import V8Math.ScreenGridEnvelope

open Set
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace V8.RealModel
noncomputable section
namespace ScreenGrid

def frozenLoss (ρ center other x : ℝ) := ((x-other)^2+ρ*(x-center)^2)/4

theorem frozenLoss_chord {ρ : ℝ} (hρ : 0 ≤ ρ) (center other a b : ℝ)
    {p : ℝ} (hp : p ∈ Icc 0 1) :
    frozenLoss ρ center other ((1-p)*a+p*b) ≤
      (1-p)*frozenLoss ρ center other a+p*frozenLoss ρ center other b := by
  have h : 0 ≤ (1+ρ)*p*(1-p)*(b-a)^2/4 :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hρ]) hp.1)
      (sub_nonneg.mpr hp.2)) (sq_nonneg _)) (by norm_num)
  unfold frozenLoss
  linarith only [show ((1-p)*((a-other)^2+ρ*(a-center)^2)/4+
      p*((b-other)^2+ρ*(b-center)^2)/4)-
      (((1-p)*a+p*b-other)^2+ρ*((1-p)*a+p*b-center)^2)/4 =
        (1+ρ)*p*(1-p)*(b-a)^2/4 by ring,h]

theorem frozenLoss_one_sided_lipschitz {ρ center other x y : ℝ} (hρ : 0 ≤ ρ)
    (hc : center ∈ Icc 0 8) (ho : other ∈ Icc 0 8)
    (hx : x ∈ Icc 0 8) (hy : y ∈ Icc 0 8) (hxy : x ≤ y) :
    frozenLoss ρ center other y ≤ frozenLoss ρ center other x+4*(1+ρ)*(y-x) := by
  have ho' : x+y-2*other ≤ 16 := by linarith only [hx.2,hy.2,ho.1]
  have hc' : x+y-2*center ≤ 16 := by linarith only [hx.2,hy.2,hc.1]
  have hB : (x+y-2*other)+ρ*(x+y-2*center) ≤ 16*(1+ρ) := by
    linarith only [ho',mul_le_mul_of_nonneg_left hc' hρ]
  have hC := mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hxy)
  unfold frozenLoss
  nlinarith only [hC]

theorem cut_cell_count_error {R X s : ℝ} (hR : 0 < R)
    (hX : X ∈ Icc 0 R) (hs : s ∈ Icc 0 R) :
    0 ≤ min X s - s*(X/R) ∧ min X s - s*(X/R) ≤ X*(R-X)/R := by
  constructor
  · apply sub_nonneg.mpr
    rw [← mul_div_assoc,div_le_iff₀ hR]
    rcases le_total X s with h|h
    · rw [min_eq_left h,mul_comm s X]
      exact mul_le_mul_of_nonneg_left hs.2 hX.1
    · rw [min_eq_right h]
      exact mul_le_mul_of_nonneg_left hX.2 hs.1
  · rw [sub_le_iff_le_add,← mul_div_assoc,← add_div,le_div_iff₀ hR]
    rcases le_total X s with h|h
    · rw [min_eq_left h]
      nlinarith only [mul_nonneg hX.1 (sub_nonneg.mpr h)]
    · rw [min_eq_right h]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hX.2) (sub_nonneg.mpr h)]

theorem cut_cell_frozen_rounding {ρ center other low gap R X s : ℝ} (hρ : 0 ≤ ρ)
    (hc : center ∈ Icc 0 8) (ho : other ∈ Icc 0 8) (hR : 0 < R)
    (hX : X ∈ Icc 0 R) (hs : s ∈ Icc 0 R) (hg : 0 ≤ gap)
    (hlow : 0 ≤ low) (hhigh : low+gap*s ≤ 8) :
    frozenLoss ρ center other (low+gap*min X s) ≤
      (1-X/R)*frozenLoss ρ center other low+
      (X/R)*frozenLoss ρ center other (low+gap*s)+
      4*(1+ρ)*gap*(X*(R-X)/R) := by
  let p := X/R
  have hp : p ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hX.1 hR.le,(div_le_one hR).2 hX.2⟩
  have h := cut_cell_count_error hR hX hs
  have h1 : low+gap*(s*p) ≤ low+gap*min X s :=
    add_le_add_right (mul_le_mul_of_nonneg_left (sub_nonneg.mp h.1) hg) _
  have h2 : low+gap*min X s ≤ low+gap*s :=
    add_le_add_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hg) _
  have hl : low+gap*(s*p) ∈ Icc 0 8 := ⟨add_nonneg hlow (mul_nonneg hg (mul_nonneg hs.1 hp.1)),h1.trans (h2.trans hhigh)⟩
  have hh : low+gap*min X s ∈ Icc 0 8 := ⟨hl.1.trans h1,h2.trans hhigh⟩
  have hL := frozenLoss_one_sided_lipschitz hρ hc ho hl hh h1
  have hC := frozenLoss_chord hρ center other low (low+gap*s) hp
  rw [show (1-p)*low+p*(low+gap*s)=low+gap*(s*p) by ring] at hC
  have hY : low+gap*min X s-(low+gap*(s*p)) ≤ gap*(X*(R-X)/R) := by
    rw [show low+gap*min X s-(low+gap*(s*p))=gap*(min X s-s*p) by ring]
    exact mul_le_mul_of_nonneg_left h.2 hg
  have hG := mul_le_mul_of_nonneg_left hY (by linarith only [hρ] : 0 ≤ 4*(1+ρ))
  change _ ≤ (1-p)*_+p*_+_
  nlinarith only [hL,hC,hG]

theorem cut_cell_factorial_error {R p : ℝ} (hR : 2 ≤ R) :
    (R-1)*p*(1-p) ≤ R*(R-1)/8 := by
  have h : p*(1-p) ≤ 1/4 := by nlinarith only [sq_nonneg (p-1/2)]
  have h₁ := mul_le_mul_of_nonneg_left h (by linarith only [hR] : 0 ≤ R-1)
  nlinarith only [h₁,mul_nonneg (show 0 ≤ R-1 by linarith only [hR]) (show 0 ≤ R-2 by linarith only [hR])]

end ScreenGrid
end
end V8.RealModel