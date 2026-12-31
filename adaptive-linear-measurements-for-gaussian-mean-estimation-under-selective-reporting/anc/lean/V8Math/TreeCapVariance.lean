import V8Math.TreeCapBias

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 180000

namespace V8.RealModel
noncomputable section
namespace Search

theorem cap_difference_abs_le (x y k : ℝ) : |min x k-min y k| ≤ |x-y| := by
  rcases le_total x y with h|h
  · have hl := min_le_min h (le_refl k)
    rw [abs_of_nonpos (sub_nonpos.mpr hl),abs_of_nonpos (sub_nonpos.mpr h)]
    rcases le_or_gt k x with hx|hx
    · rw [min_eq_right hx,min_eq_right (hx.trans h)]
      linarith
    · rw [min_eq_left hx.le]
      have hy := min_le_left y k
      linarith
  · have hl := min_le_min h (le_refl k)
    rw [abs_of_nonneg (sub_nonneg.mpr hl),abs_of_nonneg (sub_nonneg.mpr h)]
    rcases le_or_gt k y with hy|hy
    · rw [min_eq_right hy,min_eq_right (hy.trans h)]
      linarith
    · rw [min_eq_left hy.le]
      have hx := min_le_left x k
      linarith

theorem cap_difference_sq_le (x y k : ℝ) : (min x k-min y k)^2 ≤ (x-y)^2 := by
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (min x k-min y k))
    (cap_difference_abs_le x y k) 2

theorem cap_difference_sq_far {x y k center : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hk : 0 ≤ k) (hc : 0 < center) (hfar : 2*k ≤ center) :
    (min x k-min y k)^2 ≤ 16*k^2/center^4*((x-center)^4+(y-center)^4) := by
  have h0x : 0 ≤ min x k := le_min hx hk
  have h0y : 0 ≤ min y k := le_min hy hk
  have hxk := min_le_right x k
  have hyk := min_le_right y k
  have hb : (min x k-min y k)^2 ≤ k^2 := by
    rw [← sq_abs (min x k-min y k)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩) 2
  have hterm (z : ℝ) (hz : z ≤ k) : center^4 ≤ 16*(z-center)^4 := by
    have h : center/2 ≤ center-z := by linarith
    have hp := pow_le_pow_left₀ (show 0 ≤ center/2 by positivity) h 4
    rw [show (center-z)^4 = (z-center)^4 by ring] at hp
    nlinarith only [hp,show (center/2)^4=center^4/16 by ring]
  rcases le_or_gt x k with h|h
  · apply hb.trans
    rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos hc _)]
    nlinarith only [mul_le_mul_of_nonneg_left (hterm x h) (sq_nonneg k),
      mul_nonneg (sq_nonneg k) (pow_nonneg (sq_nonneg (y-center)) 2),
      show ((y-center)^2)^2=(y-center)^4 by ring]
  · rcases le_or_gt y k with h'|h'
    · apply hb.trans
      rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos hc _)]
      nlinarith only [mul_le_mul_of_nonneg_left (hterm y h') (sq_nonneg k),
        mul_nonneg (sq_nonneg k) (pow_nonneg (sq_nonneg (x-center)) 2),
        show ((x-center)^2)^2=(x-center)^4 by ring]
    · rw [min_eq_right h.le,min_eq_right h'.le,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)]
      exact mul_nonneg (by positivity)
        (add_nonneg (Even.pow_nonneg (by decide : Even (4:ℕ)) _) (Even.pow_nonneg (by decide : Even (4:ℕ)) _))

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem cap_difference_second {X Y : Ω → ℝ} (k : ℝ)
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (herr : Integrable (fun z => (X z-Y z)^2) μ) :
    Integrable (fun z => (min (X z) k-min (Y z) k)^2) μ ∧
      (∫ z, (min (X z) k-min (Y z) k)^2 ∂μ) ≤ ∫ z, (X z-Y z)^2 ∂μ := by
  have hkmeas : AEMeasurable (fun _ : Ω => k) μ := aemeasurable_const
  have hmeas : AEStronglyMeasurable (fun z => (min (X z) k-min (Y z) k)^2) μ :=
    (((hX.min hkmeas).sub (hY.min hkmeas)).pow_const 2).aestronglyMeasurable
  have hle := ae_of_all μ (fun z => cap_difference_sq_le (X z) (Y z) k)
  have hi : Integrable (fun z => (min (X z) k-min (Y z) k)^2) μ :=
    herr.mono' hmeas (hle.mono fun z hz => by
      rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)])
  exact ⟨hi,integral_mono_ae hi herr hle⟩

theorem cap_difference_second_far {X Y : Ω → ℝ} {k center : ℝ}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (hX0 : ∀ᵐ z ∂μ, 0 ≤ X z) (hY0 : ∀ᵐ z ∂μ, 0 ≤ Y z)
    (hk : 0 ≤ k) (hc : 0 < center) (hfar : 2*k ≤ center)
    (hX₄ : Integrable (fun z => (X z-center)^4) μ)
    (hY₄ : Integrable (fun z => (Y z-center)^4) μ) :
    Integrable (fun z => (min (X z) k-min (Y z) k)^2) μ ∧
      (∫ z, (min (X z) k-min (Y z) k)^2 ∂μ) ≤
        16*k^2/center^4*((∫ z, (X z-center)^4 ∂μ)+(∫ z, (Y z-center)^4 ∂μ)) := by
  have hkmeas : AEMeasurable (fun _ : Ω => k) μ := aemeasurable_const
  have hmeas : AEStronglyMeasurable (fun z => (min (X z) k-min (Y z) k)^2) μ :=
    (((hX.min hkmeas).sub (hY.min hkmeas)).pow_const 2).aestronglyMeasurable
  have hle := hX0.mp (hY0.mono (fun z hy hx => cap_difference_sq_far hx hy hk hc hfar))
  have hb := (hX₄.add hY₄).const_mul (16*k^2/center^4)
  have hi : Integrable (fun z => (min (X z) k-min (Y z) k)^2) μ :=
    hb.mono' hmeas (hle.mono fun z hz => by
      rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)])
  refine ⟨hi,(integral_mono_ae hi hb hle).trans_eq ?_⟩
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add hX₄ hY₄]

end Search
end
end V8.RealModel

