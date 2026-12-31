import V8Math.TreeIntegratedMoment
import V8Math.PilotGood

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 420000

namespace V8.RealModel
noncomputable section
namespace Search

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure Y} [SFinite ν]

theorem integral_absolute_le_sqrt {f : Ω → ℝ} (hf : MemLp f 2 P) :
    (∫ x, ‖f x‖ ∂P) ≤ √(∫ x, f x^2 ∂P) := by
  have h := integral_cauchy hf.norm (memLp_const (1:ℝ) : MemLp (fun _ : Ω => (1:ℝ)) 2 P)
  simp only [mul_one,one_pow,integral_const,probReal_univ,one_smul,sqrt_one,
    Real.norm_eq_abs,sq_abs] at h
  rw [show (∫ x, ‖f x‖ ∂P) = ∫ x, |f x| ∂P by simp only [Real.norm_eq_abs]]
  exact (le_abs_self _).trans h

theorem integrable_product_of_second_envelope {F : Ω × Y → ℝ} (mF : Measurable F)
    {w : Y → ℝ} (mw : Measurable w) (hw : ∀ᵐ y ∂ν, 0 < w y) (hi : Integrable w ν)
    (hs : ∀ᵐ y ∂ν, Integrable (fun ω => (F (ω,y))^2) P)
    (hB : ∀ᵐ y ∂ν, (∫ ω, (F (ω,y))^2 ∂P) ≤ (w y)^2) :
    Integrable F (P.prod ν) ∧ Integrable (fun z => (F z)^2/w z.2) (P.prod ν) := by
  have hFm (y : Y) : Measurable (fun ω => F (ω,y)) :=
    mF.comp (measurable_id.prodMk measurable_const)
  have hlp : ∀ᵐ y ∂ν, MemLp (fun ω => F (ω,y)) 2 P :=
    hs.mono fun y hy => (memLp_two_iff_integrable_sq (hFm y).aestronglyMeasurable).mpr hy
  have hBound : ∀ᵐ y ∂ν, (∫ ω, ‖F (ω,y)‖ ∂P) ≤ w y := by
    filter_upwards [hlp,hB,hw] with y hy h₂ hp
    have h := (integral_absolute_le_sqrt hy).trans (sqrt_le_sqrt h₂)
    rwa [sqrt_sq hp.le] at h
  have hNorm : AEStronglyMeasurable (fun y => ∫ ω, ‖F (ω,y)‖ ∂P) ν :=
    mF.norm.aestronglyMeasurable.prod_swap.integral_prod_right'
  have hInt : Integrable F (P.prod ν) := (integrable_prod_iff' mF.aestronglyMeasurable).mpr
    ⟨hlp.mono (fun _ h => h.integrable (by norm_num)),
      hi.mono' hNorm (hBound.mono fun y hy => by
        rwa [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))])⟩
  let G := fun z : Ω × Y => (F z)^2/w z.2
  have mG : Measurable G := (mF.pow_const 2).div (mw.comp measurable_snd)
  have hGB : ∀ᵐ y ∂ν, (∫ ω, ‖G (ω,y)‖ ∂P) ≤ w y := by
    filter_upwards [hB,hw] with y hy hp
    have he (ω : Ω) : ‖G (ω,y)‖ = (F (ω,y))^2/w y := by
      rw [Real.norm_eq_abs,abs_of_nonneg]
      exact div_nonneg (sq_nonneg _) hp.le
    simp_rw [he]
    rw [integral_div]
    exact (div_le_iff₀ hp).mpr (hy.trans_eq (sq _))
  have hGN : AEStronglyMeasurable (fun y => ∫ ω, ‖G (ω,y)‖ ∂P) ν :=
    mG.norm.aestronglyMeasurable.prod_swap.integral_prod_right'
  exact ⟨hInt,(integrable_prod_iff' mG.aestronglyMeasurable).mpr
    ⟨hs.mono (fun y hy => hy.div_const (w y)),
      hi.mono' hGN (hGB.mono fun y hy => by
        rwa [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))])⟩⟩

theorem norm_integrated_envelope {F : Ω × Y → ℝ} (mF : Measurable F)
    {w : Y → ℝ} (mw : Measurable w) (hw : ∀ᵐ y ∂ν, 0 < w y) (hi : Integrable w ν)
    (hI : 0 < ∫ y, w y ∂ν)
    (hs : ∀ᵐ y ∂ν, Integrable (fun ω => (F (ω,y))^2) P)
    (hB : ∀ᵐ y ∂ν, (∫ ω, (F (ω,y))^2 ∂P) ≤ (w y)^2) :
    √(∫ ω, (∫ y, F (ω,y) ∂ν)^2 ∂P) ≤ ∫ y, w y ∂ν := by
  have h := integrable_product_of_second_envelope mF mw hw hi hs hB
  have hh := sqrt_le_sqrt (integrate_second_envelope hw hi hI h.1 h.2 hB)
  rwa [sqrt_sq hI.le] at hh

theorem mean_integrated_envelope {F : Ω × Y → ℝ} (hF : Integrable F (P.prod ν))
    {w : Y → ℝ} (hw : Integrable w ν)
    (hB : ∀ᵐ y ∂ν, |∫ ω, F (ω,y) ∂P| ≤ w y) :
    |∫ ω, ∫ y, F (ω,y) ∂ν ∂P| ≤ ∫ y, w y ∂ν := by
  rw [← integral_prod _ hF,integral_prod_symm _ hF]
  refine abs_integral_le_integral_abs.trans ?_
  exact integral_mono_ae hF.integral_prod_right.abs hw hB

end Search
end
end V8.RealModel

