import V8Math.OrderLp

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 200000

namespace V8.RealModel
noncomputable section
namespace Ranks

variable {s τ t ζ : ℝ}

theorem logExcess_truncated_second (hs : 0 < s) (hsτ : s ≤ τ) (hτ : τ ≤ 1) :
    (∫ x in Ioc 0 s, logExcess τ x ^ 2 ∂uniformCoin) =
      s*(2+2*(log τ-log s)+(log τ-log s)^2) := by
  let c := log τ-log s
  have i2 := logExcess_sq hs (hsτ.trans hτ)
  have i1 : Integrable (logExcess s) uniformCoin :=
    ((memLp_two_iff_integrable_sq (logExcess_meas s).aestronglyMeasurable).mpr i2.1).integrable one_le_two
  have i0 : Integrable (cutHit s) uniformCoin := (integrable_const _).indicator measurableSet_Ioc
  have he : (Ioc 0 s).indicator (fun x => logExcess τ x^2) =
      fun x => logExcess s x^2 + 2*c*logExcess s x + c^2*cutHit s x := by
    funext x
    by_cases hx : x ∈ Ioc 0 s
    · have hy : x ∈ Ioc 0 τ := ⟨hx.1,hx.2.trans hsτ⟩
      simp only [indicator_of_mem hx,logExcess,indicator_of_mem hy,cutHit,mul_one,c]
      ring
    · simp [logExcess,cutHit,indicator_of_notMem hx]
  rw [← integral_indicator measurableSet_Ioc,he]
  change (∫ x, logExcess s x ^ 2 + 2*c*logExcess s x + c^2*cutHit s x ∂uniformCoin) = _
  have h₁ := integral_add i2.1 (i1.const_mul (2*c))
  have h₂ := integral_add (i2.1.add (i1.const_mul (2*c))) (i0.const_mul (c^2))
  simp only [Pi.add_apply] at h₂
  rw [h₂,h₁,integral_const_mul,integral_const_mul,i2.2,
    logExcess_mean hs (hsτ.trans hτ),cutHit_mean hs.le (hsτ.trans hτ)]
  unfold c
  ring

theorem normalized_excess_second_le {f : ℝ → ℝ} (hf : LogLip f (6/t)) (ht : 0 < t)
    (hs : 0 < s) (hsτ : s ≤ τ) (hτ : τ ≤ 1) (hζ : 0 ≤ ζ)
    (hmain : ∀ x ∈ Ioc s τ, |t*excess f τ x-logExcess τ x| ≤ ζ) :
    (∫ x, (t*excess f τ x)^2 ∂uniformCoin) ≤
      τ*(2+2*ζ+ζ^2) + 36*s*(2+2*(log τ-log s)+(log τ-log s)^2) := by
  have htp := hs.trans_le hsτ
  have i2 := logExcess_sq htp hτ
  have i1 : Integrable (logExcess τ) uniformCoin :=
    ((memLp_two_iff_integrable_sq (logExcess_meas τ).aestronglyMeasurable).mpr i2.1).integrable one_le_two
  have i0 : Integrable (cutHit τ) uniformCoin := (integrable_const _).indicator measurableSet_Ioc
  have htail := i2.1.indicator (measurableSet_Ioc (a := (0:ℝ)) (b := s))
  have hi := ((hf.excess_lp htp hτ).const_mul t).integrable_sq
  have ha : ∀ᵐ x ∂uniformCoin, (t*excess f τ x)^2 ≤
      logExcess τ x ^ 2 + (2*ζ)*logExcess τ x + ζ^2*cutHit τ x +
        36*(Ioc 0 s).indicator (fun u => logExcess τ u^2) x := by
    filter_upwards [coin_interior] with x hx
    have hnn : 0 ≤ t*excess f τ x := mul_nonneg ht.le (le_max_right _ _)
    have hlog := logExcess_nn τ x
    rcases le_or_gt x s with hxs | hxs
    · have hl := mul_le_mul_of_nonneg_left (hf.truncate hx.1 htp) ht.le
      have he : t*(6/t*logExcess τ x) = 6*logExcess τ x := by
        field_simp
      rw [he] at hl
      rw [indicator_of_mem (show x ∈ Ioc (0:ℝ) s from ⟨hx.1,hxs⟩)]
      have hp := pow_le_pow_left₀ hnn hl 2
      nlinarith only [hp,sq_nonneg (logExcess τ x),mul_nonneg hζ hlog,
        mul_nonneg (sq_nonneg ζ) (cutHit_bounds τ x).1]
    rcases le_or_gt x τ with hxt | hxt
    · have hh := (abs_le.mp (hmain x ⟨hxs,hxt⟩)).2
      have hp := pow_le_pow_left₀ hnn (show t*excess f τ x ≤ logExcess τ x+ζ by linarith only [hh]) 2
      rw [indicator_of_notMem (show x ∉ Ioc (0:ℝ) s from fun h => hxs.not_ge h.2),
        cutHit,indicator_of_mem (show x ∈ Ioc (0:ℝ) τ from ⟨hx.1,hxt⟩)]
      nlinarith only [hp]
    · have hno : x ∉ Ioc (0:ℝ) τ := fun h => hxt.not_ge h.2
      rw [hf.high htp hxt.le,logExcess,indicator_of_notMem hno,cutHit,indicator_of_notMem hno,
        indicator_of_notMem (show x ∉ Ioc (0:ℝ) s from fun h => hxs.not_ge h.2)]
      norm_num
  have hB := ((i2.1.add (i1.const_mul (2*ζ))).add (i0.const_mul (ζ^2))).add (htail.const_mul (36:ℝ))
  apply (integral_mono_ae hi hB ha).trans_eq
  change (∫ x, logExcess τ x ^ 2 + (2*ζ)*logExcess τ x + ζ^2*cutHit τ x +
    36*(Ioc 0 s).indicator (fun u => logExcess τ u^2) x ∂uniformCoin) = _
  have h₁ := integral_add i2.1 (i1.const_mul (2*ζ))
  have h₂ := integral_add (i2.1.add (i1.const_mul (2*ζ))) (i0.const_mul (ζ^2))
  have h₃ := integral_add ((i2.1.add (i1.const_mul (2*ζ))).add (i0.const_mul (ζ^2)))
    (htail.const_mul (36:ℝ))
  simp only [Pi.add_apply] at h₂ h₃
  rw [h₃,h₂,h₁,integral_const_mul,integral_const_mul,integral_const_mul,integral_indicator measurableSet_Ioc,
    i2.2,logExcess_mean htp hτ,cutHit_mean htp.le hτ,logExcess_truncated_second hs hsτ hτ]
  ring

end Ranks
end
end V8.RealModel

