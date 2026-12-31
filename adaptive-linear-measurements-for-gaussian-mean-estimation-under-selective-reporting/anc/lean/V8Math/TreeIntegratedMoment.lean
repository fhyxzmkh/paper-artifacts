import V8Math.TreeCapVariance

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 450000

namespace V8.RealModel
noncomputable section
namespace Search

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]

private theorem weighted_integral_sq_le {ν : Measure Y} {w f : Y → ℝ}
    (hw : ∀ᵐ y ∂ν, 0 < w y) (hi : Integrable w ν) (hf : Integrable f ν)
    (hf₂ : Integrable (fun y => (f y)^2/w y) ν) (hW : 0 < ∫ y, w y ∂ν) :
    (∫ y, f y ∂ν)^2 ≤ (∫ y, w y ∂ν)*(∫ y, (f y)^2/w y ∂ν) := by
  let a := (∫ y, f y ∂ν)/(∫ y, w y ∂ν)
  have hnonneg : ∀ᵐ y ∂ν, 0 ≤ f y^2/w y-2*a*f y+a^2*w y := by
    filter_upwards [hw] with y hy
    have he : f y^2/w y-2*a*f y+a^2*w y = (f y-a*w y)^2/w y := by
      field_simp [hy.ne']
      ring
    rw [he]
    exact div_nonneg (sq_nonneg _) hy.le
  have h := integral_nonneg_of_ae hnonneg
  have hf' : Integrable (fun y => 2*a*f y) ν := hf.const_mul _
  have hw' : Integrable (fun y => a^2*w y) ν := hi.const_mul _
  have hf'' : Integrable (fun y => (f y)^2/w y-2*a*f y) ν := hf₂.sub hf'
  rw [integral_add hf'' hw',integral_sub hf₂ hf',integral_const_mul,integral_const_mul] at h
  have hh := mul_nonneg (show 0 ≤ (∫ y, w y ∂ν) by exact hW.le) h
  have hEq : (∫ y, w y ∂ν)*((∫ y, f y^2/w y ∂ν)-2*a*(∫ y, f y ∂ν)+a^2*(∫ y, w y ∂ν)) =
      (∫ y, w y ∂ν)*(∫ y, f y^2/w y ∂ν)-(∫ y, f y ∂ν)^2 := by
    dsimp only [a]
    field_simp [hW.ne']
    ring
  rw [hEq] at hh
  linarith only [hh]

theorem integrate_second_envelope_with_moment {P : Measure Ω} [SFinite P] {ν : Measure Y} [SFinite ν]
    {F : Ω × Y → ℝ} {w : Y → ℝ} (hw : ∀ᵐ y ∂ν, 0 < w y)
    (hwI : Integrable w ν) (hW : 0 < ∫ y, w y ∂ν)
    (hF₁ : Integrable F (P.prod ν))
    (hF₂ : Integrable (fun z => (F z)^2/w z.2) (P.prod ν))
    (hBound : ∀ᵐ y ∂ν, ∫ ω, (F (ω,y))^2 ∂P ≤ (w y)^2) :
    Integrable (fun ω => (∫ y, F (ω,y) ∂ν)^2) P ∧
    (∫ ω, (∫ y, F (ω,y) ∂ν)^2 ∂P) ≤ (∫ y, w y ∂ν)^2 := by
  have hA : Integrable (fun ω => ∫ y, (F (ω,y))^2/w y ∂ν) P := hF₂.integral_prod_left
  have hB : ∀ᵐ ω ∂P, (∫ y, F (ω,y) ∂ν)^2 ≤
      (∫ y, w y ∂ν)*(∫ y, (F (ω,y))^2/w y ∂ν) := by
    filter_upwards [hF₁.prod_right_ae,hF₂.prod_right_ae] with ω h₁ h₂
    exact weighted_integral_sq_le hw hwI h₁ h₂ hW
  have hI : Integrable (fun ω => (∫ y, F (ω,y) ∂ν)^2) P := by
    refine (hA.const_mul (∫ y, w y ∂ν)).mono' (hF₁.integral_prod_left.aestronglyMeasurable.pow 2) ?_
    exact hB.mono (fun ω h => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (∫ y, F (ω,y) ∂ν))]
      exact h)
  have hh := integral_mono_ae hI (hA.const_mul (∫ y, w y ∂ν)) hB
  rw [integral_const_mul,← integral_prod _ hF₂,integral_prod_symm _ hF₂] at hh
  have hJ : (∫ y, ∫ ω, (F (ω,y))^2/w y ∂P ∂ν) ≤ ∫ y, w y ∂ν := by
    apply integral_mono_ae hF₂.integral_prod_right hwI
    filter_upwards [hBound,hw] with y h hy
    rw [integral_div]
    exact (div_le_div_of_nonneg_right h hy.le).trans_eq (by field_simp)
  exact ⟨hI,hh.trans ((mul_le_mul_of_nonneg_left hJ hW.le).trans_eq (by ring))⟩

theorem integrate_second_envelope {P : Measure Ω} [SFinite P] {ν : Measure Y} [SFinite ν]
    {F : Ω × Y → ℝ} {w : Y → ℝ} (hw : ∀ᵐ y ∂ν, 0 < w y)
    (hwI : Integrable w ν) (hW : 0 < ∫ y, w y ∂ν)
    (hF₁ : Integrable F (P.prod ν))
    (hF₂ : Integrable (fun z => (F z)^2/w z.2) (P.prod ν))
    (hBound : ∀ᵐ y ∂ν, ∫ ω, (F (ω,y))^2 ∂P ≤ (w y)^2) :
    (∫ ω, (∫ y, F (ω,y) ∂ν)^2 ∂P) ≤ (∫ y, w y ∂ν)^2 :=
  (integrate_second_envelope_with_moment hw hwI hW hF₁ hF₂ hBound).2

end Search
end
end V8.RealModel

