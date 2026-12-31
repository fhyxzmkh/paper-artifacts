import V8Math.AdaptiveTilt

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I] {n : ℕ} (B : Fin n → I → ℝ)
    {F G : (I → ℝ) → ℝ}

def spanAverage (F : (I → ℝ) → ℝ) (x : I → ℝ) :=
  ∫ y, F (redraw B x y) ∂gaussianRows I

def Visible (B : Fin n → I → ℝ) (G : (I → ℝ) → ℝ) :=
  ∀ x y, G (redraw B x y) = G x

theorem redraw_fixed_meas (x : I → ℝ) : Measurable (redraw B x) :=
  redraw_meas.comp (show Measurable (fun y : I → ℝ => (B,x,y)) by fun_prop)

theorem spanAverage_meas (mf : Measurable F) : Measurable (spanAverage B F) :=
  ((mf.comp (redraw_meas.comp
    (show Measurable (fun p : (I → ℝ) × (I → ℝ) => (B,p)) by fun_prop))).stronglyMeasurable.integral_prod_right' (ν := gaussianRows I)).measurable

theorem spanAverage_visible (F : (I → ℝ) → ℝ) : Visible B (spanAverage B F) := by
  intro x y
  simp only [spanAverage,redraw_twice]

theorem spanAverage_bound (hf : UniformBound F) :
    UniformBound (spanAverage B F) := by
  obtain ⟨M,hm,h⟩ := hf
  refine ⟨M,hm,fun x => ?_⟩
  have hh := norm_integral_le_of_norm_le_const (μ := gaussianRows I)
    (f := fun y => F (redraw B x y)) (C := M) (ae_of_all _ fun y => h (redraw B x y))
  simpa only [spanAverage,Real.norm_eq_abs,probReal_univ,mul_one] using hh

theorem spanAverage_lower (mf : Measurable F) (bf : UniformBound F) {m : ℝ} (h : ∀ x, m ≤ F x)
    (x : I → ℝ) : m ≤ spanAverage B F x := by
  have hi : Integrable (fun y => F (redraw B x y)) (gaussianRows I) :=
    (bf.comp _).integrable (mf.comp (redraw_fixed_meas B x))
  have hh := integral_mono (integrable_const m) hi (fun y => h (redraw B x y))
  simpa only [spanAverage,integral_const,probReal_univ,one_smul] using hh

theorem spanAverage_integral (mf : Measurable F) (hf : Integrable F (gaussianRows I)) :
    Integrable (spanAverage B F) (gaussianRows I) ∧
    (∫ x, spanAverage B F x ∂gaussianRows I) = ∫ x, F x ∂gaussianRows I := by
  have hb : AdaptiveRows (fun _ : I → ℝ => B) := ⟨measurable_const,fun _ _ _ _ => rfl⟩
  exact hb.average mf hf (fun _ => rfl)

theorem spanAverage_test (mf : Measurable F) (hf : Integrable F (gaussianRows I))
    (mg : Measurable G) (bg : UniformBound G) (hg : Visible B G) :
    (∫ x, spanAverage B F x*G x ∂gaussianRows I) = ∫ x, F x*G x ∂gaussianRows I := by
  have he := (spanAverage_integral B (F := fun x => F x*G x) (mf.mul mg)
    (bg.mul_integrable mg hf)).2
  simp only [spanAverage,hg _ _,integral_mul_const] at he
  exact he

theorem spanAverage_const (c : ℝ) (x : I → ℝ) : spanAverage B (fun _ => c) x = c :=
  integral_eq_const (ae_of_all _ fun _ => rfl)

end
end V8.RealModel
