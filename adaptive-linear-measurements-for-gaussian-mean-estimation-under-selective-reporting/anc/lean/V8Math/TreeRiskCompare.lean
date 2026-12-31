import V8Math.PilotGood
import V8Math.LinearPlan
import Mathlib.Probability.Moments.Variance

open Real MeasureTheory ProbabilityTheory Set
open scoped Real ProbabilityTheory ENNReal
set_option autoImplicit false
set_option maxHeartbeats 360000

namespace V8.RealModel
noncomputable section
namespace Search

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A deterministic expansion keeps the mean error and the fluctuation error
separate when a preliminary estimator is corrected. -/
theorem add_correction_risk_le {X D : Ω → ℝ} (hX : MemLp X 2 P) (hD : MemLp D 2 P) :
    (∫ z, (X z+D z)^2 ∂P) ≤
      (∫ z, X z^2 ∂P)+2*|∫ z, X z ∂P| * |∫ z, D z ∂P|+
        2*√(variance X P)*√(∫ z, D z^2 ∂P)+(∫ z, D z^2 ∂P) := by
  let a := ∫ z, X z ∂P
  let b := ∫ z, D z ∂P
  let U := fun z => X z-a
  have hU : MemLp U 2 P := hX.sub (memLp_const a)
  have hD₁ := hD.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have he (z : Ω) : (X z+D z)^2 = X z^2+(2*(U z*D z)+(2*a*D z+D z^2)) := by
    dsimp [U]
    ring
  have hiU : Integrable (fun z => 2*(U z*D z)) P := (hU.integrable_mul hD).const_mul _
  have hiA : Integrable (fun z => 2*a*D z) P := hD₁.const_mul _
  have hiD : Integrable (fun z => 2*a*D z+D z^2) P := hiA.add hD.integrable_sq
  have hi : Integrable (fun z => 2*(U z*D z)+(2*a*D z+D z^2)) P := hiU.add hiD
  simp_rw [he]
  rw [integral_add hX.integrable_sq hi,integral_add hiU hiD,integral_add hiA hD.integrable_sq,
    integral_const_mul,integral_const_mul]
  have hV : (∫ z, U z^2 ∂P) = variance X P := by
    rw [variance_eq_integral hX.aemeasurable]
  have hUD := integral_cauchy hU hD
  rw [hV] at hUD
  have hAbs : a*b ≤ |a| * |b| := by rw [← abs_mul]; exact le_abs_self _
  dsimp only [a,b] at hAbs
  linarith only [hAbs,(le_abs_self (∫ z, U z*D z ∂P)).trans hUD]

/-- A projected payload agrees with the intended statistic on the good event.
Only its failure probability needs to be added to the unprojected risk. -/
theorem projected_exception_risk_ae {good : Set Ω} (mg : MeasurableSet good)
    {Y X : Ω → ℝ} {μ : ℝ} (hμ : μ ∈ Icc (-1:ℝ) 1)
    (mY : Measurable Y) (hInside : ∀ z, Y z ∈ Icc (-1:ℝ) 1)
    (hGood : ∀ᵐ z ∂P, z ∈ good → Y z = clipLocation (X z))
    (hX : Integrable (fun z => (X z-μ)^2) P) :
    (∫ z, (Y z-μ)^2 ∂P) ≤ (∫ z, (X z-μ)^2 ∂P)+4*P.real goodᶜ := by
  have hFour (z : Ω) : (Y z-μ)^2 ≤ 4 := by
    have hi := hInside z
    have hb : |Y z-μ| ≤ 2 := abs_le.mpr ⟨by linarith [hi.1,hμ.2],by linarith [hi.2,hμ.1]⟩
    simpa only [sq_abs,show (2:ℝ)^2=4 by norm_num] using
      pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hI : Integrable (fun z => (Y z-μ)^2) P := Integrable.of_bound
    (((mY.sub_const μ).pow_const 2).aestronglyMeasurable) 4
    (ae_of_all _ (fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (Y z-μ))]
      exact hFour z))
  let bad := goodᶜ.indicator (fun _ => (4:ℝ))
  have hiB : Integrable bad P := (integrable_const _).indicator mg.compl
  have hle : ∀ᵐ z ∂P, (Y z-μ)^2 ≤ (X z-μ)^2+bad z := by
    filter_upwards [hGood] with z hGood'
    by_cases hz : z ∈ good
    · rw [show bad z = 0 from indicator_of_notMem (by simpa using hz) _,add_zero,hGood' hz]
      exact clipLocation_sq hμ _
    · rw [show bad z = 4 from indicator_of_mem (by simpa using hz) _]
      exact (hFour z).trans (le_add_of_nonneg_left (sq_nonneg _))
  apply (integral_mono_ae hI (hX.add hiB) hle).trans_eq
  simp only [Pi.add_apply]
  rw [integral_add hX hiB]
  dsimp only [bad]
  rw [integral_indicator mg.compl,setIntegral_const,smul_eq_mul,mul_comm (P.real goodᶜ) 4]

theorem projected_exception_risk {good : Set Ω} (mg : MeasurableSet good)
    {Y X : Ω → ℝ} {μ : ℝ} (hμ : μ ∈ Icc (-1:ℝ) 1)
    (mY : Measurable Y) (hInside : ∀ z, Y z ∈ Icc (-1:ℝ) 1)
    (hGood : ∀ z ∈ good, Y z = clipLocation (X z))
    (hX : Integrable (fun z => (X z-μ)^2) P) :
    (∫ z, (Y z-μ)^2 ∂P) ≤ (∫ z, (X z-μ)^2 ∂P)+4*P.real goodᶜ :=
  projected_exception_risk_ae mg hμ mY hInside (ae_of_all _ hGood) hX

end Search
end
end V8.RealModel

