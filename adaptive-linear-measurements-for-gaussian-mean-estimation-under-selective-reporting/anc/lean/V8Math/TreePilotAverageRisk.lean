import V8Math.TreeReplayAbortLaw
import V8Math.TreeRiskCompare

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 510000

namespace V8.RealModel
noncomputable section
namespace Search

theorem average_projected_loss {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {Q : Measure Ω} {ν : Measure Y} [IsProbabilityMeasure Q] [IsProbabilityMeasure ν]
    {F : Ω × Y → ℝ} (mF : Measurable F) (hF0 : ∀ p, 0 ≤ F p) (hF4 : ∀ p, F p ≤ 4)
    {good : Set Y} (mg : MeasurableSet good) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ y ∈ good, (∫ p, F (p,y) ∂Q) ≤ R) :
    (∫ p, F p ∂Q.prod ν) ≤ R+4*ν.real goodᶜ := by
  have hI : Integrable F (Q.prod ν) :=
    Integrable.of_bound mF.aestronglyMeasurable 4 <|
      ae_of_all _ fun p => by simpa only [Real.norm_eq_abs,abs_of_nonneg (hF0 p)] using hF4 p
  let H := fun y => R+goodᶜ.indicator (fun _ => (4:ℝ)) y
  have hH : Integrable H ν := (integrable_const _).add ((integrable_const _).indicator mg.compl)
  rw [integral_prod_symm _ hI]
  refine (integral_mono hI.integral_prod_right hH (fun y => ?_)).trans_eq ?_
  · by_cases hy : y ∈ good
    · simpa only [H,indicator_of_notMem (show y ∉ goodᶜ from not_not_intro hy),add_zero] using h y hy
    have hY : Integrable (fun p => F (p,y)) Q :=
      Integrable.of_bound (mF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 4 <|
        ae_of_all _ fun p => by simpa only [Real.norm_eq_abs,abs_of_nonneg (hF0 (p,y))] using hF4 (p,y)
    have hFour : (∫ p, F (p,y) ∂Q) ≤ 4 := by
      have he := integral_mono hY (integrable_const 4) (fun p => hF4 (p,y))
      rwa [integral_const,probReal_univ,one_smul] at he
    exact hFour.trans (by simp [H,hy,hR])
  · change (∫ y, R+goodᶜ.indicator (fun _ => (4:ℝ)) y ∂ν) = _
    rw [integral_add (integrable_const _) ((integrable_const _).indicator mg.compl),
      integral_const,probReal_univ,one_smul,integral_indicator mg.compl,setIntegral_const,smul_eq_mul,mul_comm _ (4:ℝ)]

end Search
end
end V8.RealModel
