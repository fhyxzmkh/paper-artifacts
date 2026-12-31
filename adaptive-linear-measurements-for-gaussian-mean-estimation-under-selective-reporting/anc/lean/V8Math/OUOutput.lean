import V8Math.OUCompare

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem entropy_fenchel {a : ℝ} (ha : 0 ≤ a) (z : ℝ) :
    a*z ≤ a*Real.log a + Real.exp z - a := by
  rcases ha.eq_or_lt with e|h
  · subst a;simp [Real.exp_nonneg]
  have hk := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (z - Real.log a)) ha
  rw [Real.exp_sub,Real.exp_log h,div_mul_cancel₀ _ h.ne'] at hk
  linarith

variable {X : Type} [MeasurableSpace X]

theorem entropy_test_bound (P : Measure X) [IsProbabilityMeasure P] {f z : X → ℝ}
    (mf : Measurable f) (bf : UniformBound f) (bl : UniformBound (fun x => Real.log (f x)))
    (hf : ∀ x, 0 ≤ f x) (hn : (∫ x, f x ∂P) = 1)
    (mz : Measurable z) (bz : UniformBound z) :
    (∫ x, f x*z x ∂P) ≤ (∫ x, f x*Real.log (f x) ∂P)+(∫ x, Real.exp (z x) ∂P)-1 := by
  have hi := bf.integrable (μ := P) mf
  have hg := bl.mul_integrable mf.log hi
  have he := bz.exp.integrable (μ := P) mz.exp
  have hj : Integrable (fun x => f x*Real.log (f x)+Real.exp (z x)) P := hg.add he
  have hk : Integrable (fun x => f x*Real.log (f x)+Real.exp (z x)-f x) P := hj.sub hi
  have hh := integral_mono (bz.mul_integrable mz hi) hk (fun x => entropy_fenchel (hf x) (z x))
  rw [integral_sub hj hi,integral_add hg he,hn] at hh
  exact hh

variable {I : Type} [Fintype I] {n : ℕ} {B : Fin n → I → ℝ} {u : I → HeatDatum}

theorem ouDensity_mass (B : Fin n → I → ℝ)
    (hu : ∀ i, (∫ x, (u i).f x ∂standardG) = 1) (t : ℝ) :
    (∫ x, ouDensity B u t x ∂gaussianRows I) = 1 :=
  (spanAverage_integral B (ouValue_meas u t)
    ((ouValue_bdd u t).integrable (ouValue_meas u t))).2.trans (ouValue_mass hu t)

theorem ou_project_test (ho : OrthoRows B) (hu : ∀ i, (∫ x, (u i).f x ∂standardG) = 1)
    {z : (Fin n → ℝ) → ℝ} (mz : Measurable z) (bz : UniformBound z) :
    (∫ x, (∏ i, (u i).f (x i))*z (observeRows B x) ∂gaussianRows I) ≤
      (∑ i, leverage B i*(∫ x, (u i).f x*Real.log ((u i).f x) ∂standardG))+
      (∑ i, scalarMean (u i)^2)/2+(∫ y, Real.exp (z y) ∂gaussianRows (Fin n))-1 := by
  have hp := gaussianRows_preserving ho
  have he := entropy_test_bound (gaussianRows I) (ouDensity_meas B u 0)
    ((ouDensity_bound B u).comp (fun x => (0,x))) ((ouLog_bound B u).comp (fun x => (0,x)))
    (fun x => (ouDensity_pos B u 0 x).le) (ouDensity_mass B hu 0)
    (mz.comp hp.measurable) (bz.comp (observeRows B))
  have hv : Visible B (z ∘ observeRows B) :=
    fun x y => congrArg z (funext (redraw_answers B x y))
  have hh := spanAverage_test B (ouValue_meas u 0)
    ((ouValue_bdd u 0).integrable (ouValue_meas u 0)) (mz.comp hp.measurable)
    (bz.comp (observeRows B)) hv
  have he₁ (x : I → ℝ) : ouValue u 0 x = ∏ i, (u i).f (x i) := by
    simp only [ouValue_eq,angleHeat_zero]
  rw [preserved_integral hp mz.exp]
  simp only [he₁,Function.comp_apply] at hh
  rw [← hh]
  exact he.trans (sub_le_sub (add_le_add (ou_entropy_comparison B u ho hu) (le_refl _)) (le_refl _))

end
end V8.RealModel
