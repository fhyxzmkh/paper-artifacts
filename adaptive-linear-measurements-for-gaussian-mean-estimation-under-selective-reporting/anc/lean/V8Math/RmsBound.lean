import V8Math.GroupMax

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

structure RmsBound {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℝ) (u : ℝ) : Prop where
  lp : MemLp f 2 P
  bound : rms P f ≤ u

namespace RmsBound
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ} {u v : ℝ}

theorem relax (hf : RmsBound P f u) (h : u ≤ v) : RmsBound P f v :=
  ⟨hf.lp,hf.bound.trans h⟩

theorem add (hf : RmsBound P f u) (hg : RmsBound P g v) :
    RmsBound P (fun x => f x+g x) (u+v) :=
  ⟨hf.lp.add hg.lp,(rms_add hf.lp hg.lp).trans (add_le_add hf.bound hg.bound)⟩

theorem scale (hf : RmsBound P f u) (c : ℝ) (hc : 0 ≤ c) :
    RmsBound P (fun x => c*f x) (c*u) := by
  refine ⟨hf.lp.const_mul _,?_⟩
  rw [rms_scale,abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left hf.bound hc

theorem shrink (hg : RmsBound P g u) (mf : Measurable f) (h : ∀ᵐ x ∂P, |f x| ≤ g x) :
    RmsBound P f u := by
  have hf : MemLp f 2 P := hg.lp.mono mf.aestronglyMeasurable
    (h.mono fun x hx => by rw [Real.norm_eq_abs,Real.norm_eq_abs];exact hx.trans (le_abs_self _))
  exact ⟨hf,(rms_le hf hg.lp h).trans hg.bound⟩

theorem of_square (mf : Measurable f) (hf : Integrable (fun x => f x^2) P)
    (hu : 0 ≤ u) (hb : (∫ x, f x^2 ∂P) ≤ u^2) : RmsBound P f u :=
  ⟨(memLp_two_iff_integrable_sq mf.aestronglyMeasurable).mpr hf,Real.sqrt_le_iff.mpr ⟨hu,hb⟩⟩

theorem of_square_upper (mf : Measurable f) (hg : Integrable g P)
    (h : ∀ᵐ x ∂P, f x^2 ≤ g x) (hu : 0 ≤ u) (hb : (∫ x, g x ∂P) ≤ u^2) : RmsBound P f u := by
  have hi : Integrable (fun x => f x^2) P := by
    apply hg.mono' (mf.pow_const (2:ℕ)).aestronglyMeasurable
    filter_upwards [h] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx
  exact of_square mf hi hu ((integral_mono_ae hi hg h).trans hb)

theorem of_uniform [IsFiniteMeasure P] (hm : P.real univ ≤ 1) (mf : Measurable f)
    (hu : 0 ≤ u) (h : ∀ᵐ x ∂P, |f x| ≤ u) : RmsBound P f u := by
  have hg : RmsBound P (fun _ => u) u := by
    refine ⟨memLp_const u,(rms_const _ _).trans ?_⟩
    rw [abs_of_nonneg hu]
    exact mul_le_of_le_one_right hu (Real.sqrt_le_one.mpr hm)
  exact hg.shrink mf h

end RmsBound

theorem measurable_rms {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure X} [SFinite P] {f : Ω → X → ℝ} (mf : Measurable (Function.uncurry f)) :
    Measurable (fun t => rms P (f t)) := by
  have hm := (mf.pow_const (2:ℕ)).stronglyMeasurable.integral_prod_right' (ν := P)
  exact Real.continuous_sqrt.measurable.comp hm.measurable

end
end V8.RealModel
