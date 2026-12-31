import V8Math.BitLayer

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Encoder

variable {P : Measure ℝ} [IsProbabilityMeasure P] {g : ℝ → ℝ} {m : ℝ}

theorem median_level (f : Encoder) (mg : Measurable g) (bg : ∀ x, |g x| ≤ 1)
    (hg : (∫ x, g x ∂P) = 0) (h : ∀ x, g x*(f.f x-m) = |f.f x-m|) (z : ℝ) :
    (∫ x in f.level z, g x ∂P) = min (f.chance P z) (1-f.chance P z) := by
  have hi := Integrable.of_bound (μ := P) mg.aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs];exact bg x)
  apply le_antisymm (signed_event mg bg hg (f.level_meas z))
  rcases le_or_gt m (coin z) with hl|hl
  · have he : EqOn g (fun _ => 1) (f.level z) := by
      intro x hx
      have h₁ : 0 < f.f x-m := sub_pos.mpr (hl.trans_lt hx)
      have h₂ := h x
      rw [abs_of_pos h₁] at h₂
      exact (mul_right_cancel₀ h₁.ne') (h₂.trans (one_mul _).symm)
    rw [setIntegral_congr_fun (f.level_meas z) he,setIntegral_const,smul_eq_mul,mul_one]
    exact min_le_left _ _
  · have he : EqOn g (fun _ => -1) (f.level z)ᶜ := by
      intro x hx
      have hh : f.f x ≤ coin z := le_of_not_gt hx
      have h₁ : f.f x-m < 0 := sub_neg.mpr (hh.trans_lt hl)
      have h₂ := h x
      rw [abs_of_neg h₁] at h₂
      exact (mul_right_cancel₀ h₁.ne) (h₂.trans (neg_one_mul _).symm)
    have hh := integral_add_compl (f.level_meas z) hi
    rw [hg,setIntegral_congr_fun (f.level_meas z).compl he,setIntegral_const,smul_eq_mul,
      measureReal_compl (f.level_meas z),probReal_univ] at hh
    apply le_trans (min_le_right _ _)
    linarith

theorem deviation_layer (f : Encoder) (P : Measure ℝ) [IsProbabilityMeasure P] :
    Integrable (fun z => min (f.chance P z) (1-f.chance P z)) uniformCoin ∧
    (∫ z, min (f.chance P z) (1-f.chance P z) ∂uniformCoin) = deviation P f.f := by
  obtain ⟨m,u,mu,bu,hu,hs⟩ := median_dual P f.meas f.valid
  have iu := Integrable.of_bound (μ := P) mu.aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs];exact bu x)
  obtain ⟨hi,he⟩ := f.layer P iu
  simp_rw [f.median_level mu bu hu hs] at hi he
  refine ⟨hi,le_antisymm ?_ ?_⟩
  · obtain ⟨a,_,_,_,_,_,hd⟩ := deviation_dual P f.meas f.valid
    rw [hd,he]
    have hij : Integrable (fun x => u x * f.f x) P := (f.integrable P).bdd_mul
      mu.aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_eq_abs];exact bu x)
    have hj : Integrable (fun x => f.f x-a) P := (f.integrable P).sub (integrable_const _)
    have hle : (∫ x, u x*f.f x - u x*a ∂P) ≤ ∫ x, |f.f x-a| ∂P := by
      apply integral_mono (hij.sub (iu.mul_const _)) hj.abs
      intro x
      change u x*f.f x-u x*a ≤ |f.f x-a|
      rw [← mul_sub]
      exact (le_abs_self _).trans ((abs_mul _ _).trans_le
        (mul_le_of_le_one_left (abs_nonneg _) (bu x)))
    rwa [integral_sub hij (iu.mul_const _),integral_mul_const,hu,zero_mul,sub_zero] at hle
  · obtain ⟨_,v,mv,bv,hv,hd,_⟩ := deviation_dual P f.meas f.valid
    have iv := Integrable.of_bound (μ := P) mv.aestronglyMeasurable 1
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs];exact bv x)
    rw [← hd,← (f.layer P iv).2]
    exact integral_mono (f.layer P iv).1 hi (fun z => signed_event mv bv hv (f.level_meas z))

end Encoder

end
end V8.RealModel
