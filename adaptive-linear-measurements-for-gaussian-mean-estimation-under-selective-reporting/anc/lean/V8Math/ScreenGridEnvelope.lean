import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace V8.RealModel
namespace ScreenGrid

theorem pair_envelope_bound {ι : Type} {mean second : ι → ℝ} {ρ base v f g : ℝ}
    (hb : ∀ i, base ≤ mean i)
    (hv : ∀ i, (1+ρ)*(second i-(mean i)^2) ≤ v)
    (hf : ∀ i, (1+ρ)*(second i-(mean i)^2)+(mean i-base)^2 ≤ f)
    (hg : ∀ i, (1+ρ)*(second i-(mean i)^2)+(mean i-base)^2-(2/5)*(mean i-base) ≤ g)
    (i j : ι) :
    ((1+ρ)*(second i+second j)-ρ*((mean i)^2+(mean j)^2)-2*mean i*mean j)/4 ≤
      max (2*v+1/25) (f+g)/4 := by
  let V := fun a => (1+ρ)*(second a-(mean a)^2)
  let D := fun a => mean a-base
  have hD (a : ι) : 0 ≤ D a := sub_nonneg.mpr (hb a)
  have he : (1+ρ)*(second i+second j)-ρ*((mean i)^2+(mean j)^2)-2*mean i*mean j =
    V i+V j+(D i-D j)^2 := by dsimp [V,D]; ring
  rw [he]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  by_cases hi : (1/5:ℝ) ≤ D i
  · apply le_max_of_le_right
    have h := mul_le_mul_of_nonneg_right hi (hD j)
    have h₁ : V i+D i^2 ≤ f := hf i
    have h₂ : V j+D j^2-(2/5)*D j ≤ g := hg j
    nlinarith only [h,h₁,h₂]
  by_cases hj : (1/5:ℝ) ≤ D j
  · apply le_max_of_le_right
    have h := mul_le_mul_of_nonneg_right hj (hD i)
    have h₁ : V j+D j^2 ≤ f := hf j
    have h₂ : V i+D i^2-(2/5)*D i ≤ g := hg i
    nlinarith only [h,h₁,h₂]
  · apply le_max_of_le_left
    have hd : |D i-D j| ≤ (1/5:ℝ) := abs_le.mpr
      ⟨by linarith only [hD i,lt_of_not_ge hj],by linarith only [hD j,lt_of_not_ge hi]⟩
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs] at hsq
    have h₁ : V i ≤ v := hv i
    have h₂ : V j ≤ v := hv j
    linarith only [hsq,h₁,h₂]

theorem pair_rounded_moment_bound {mean₁ mean₂ first₁ first₂ second₁ second₂ sq₁ sq₂ ρ : ℝ}
    (hρ : 0 ≤ ρ) (h₁ : 0 ≤ first₁) (h₂ : 0 ≤ first₂)
    (hm₁ : first₁ ≤ mean₁) (hm₂ : first₂ ≤ mean₂)
    (hs₁ : second₁ ≤ sq₁) (hs₂ : second₂ ≤ sq₂) :
    ((mean₁-mean₂)^2+(1+ρ)*(second₁-mean₁^2+second₂-mean₂^2))/4 ≤
      ((1+ρ)*(sq₁+sq₂)-ρ*(first₁^2+first₂^2)-2*first₁*first₂)/4 := by
  have hx₁ := pow_le_pow_left₀ h₁ hm₁ 2
  have hx₂ := pow_le_pow_left₀ h₂ hm₂ 2
  have hprod := mul_le_mul hm₁ hm₂ h₂ (h₁.trans hm₁)
  have hM := mul_le_mul_of_nonneg_left (add_le_add hx₁ hx₂) hρ
  have hS := mul_le_mul_of_nonneg_left (add_le_add hs₁ hs₂) (by linarith only [hρ] : 0 ≤ 1+ρ)
  nlinarith only [hprod,hM,hS]

end ScreenGrid
end V8.RealModel
