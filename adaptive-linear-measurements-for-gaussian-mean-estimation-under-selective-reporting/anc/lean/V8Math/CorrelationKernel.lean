import V8Math.CapNoise
import Mathlib.Analysis.InnerProductSpace.Adjoint

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem inner_total_ext {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : I → E} (hu : (Submodule.span ℝ (Set.range u)).topologicalClosure = ⊤)
    {x y : E} (h : ∀ i, inner ℝ (u i) x = inner ℝ (u i) y) : x = y := by
  have hd : Dense (Submodule.span ℝ (Set.range u) : Set E) := by
    rw [dense_iff_closure_eq,← Submodule.topologicalClosure_coe,hu]
    rfl
  have he : innerSL ℝ x = innerSL ℝ y := by
    apply ContinuousLinearMap.ext_on hd
    rintro _ ⟨i,rfl⟩
    change inner ℝ x (u i) = inner ℝ y (u i)
    rw [real_inner_comm (u i) x,real_inner_comm (u i) y]
    exact h i
  exact ext_inner_right ℝ (fun z => DFunLike.congr_fun he z)

abbrev LineL2 := Lp ℝ 2 standardG

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {A B : LineL2 →L[ℝ] E} {ρ : ℝ}

open ContinuousLinearMap

theorem cross_tilt_adjoint
    (h : ∀ s t, inner ℝ (A (tiltVector s)) (B (tiltVector t)) = Real.exp (s*(ρ*t))) (t : ℝ) :
    adjoint A (B (tiltVector t)) = tiltVector (ρ*t) := by
  apply inner_total_ext tiltVector_span
  intro s
  rw [adjoint_inner_right,h,inner_tiltVector]

theorem cross_normal_series
    (h : ∀ s t, inner ℝ (A (tiltVector s)) (B (tiltVector t)) = Real.exp (s*(ρ*t)))
    (f : LineL2) :
    (fun n => gaussianSeries (adjoint B (A f)) n) =
      fun n => ρ^n * gaussianSeries f n := by
  apply tiltSeries_unique (gaussianSeries_transform (adjoint B (A f)))
  intro t
  have eq (g : LineL2) (u : ℝ) :
      (∫ x, g x * shiftLikelihood u x ∂standardG) = inner ℝ (tiltVector u) g := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(shiftLikelihood_lp u).coeFn_toLp] with x hx
    simp only [tiltVector,RCLike.inner_apply,conj_trivial,hx]
  rw [eq,adjoint_inner_right,← adjoint_inner_left A,cross_tilt_adjoint h,← eq]
  apply (gaussianSeries_transform f (ρ*t)).congr_fun
  intro n
  simp only [tiltSeriesTerm,mul_pow]
  ring

/-- Correlation identity for any two linear maps with the Gaussian
    cross-kernel on exponential vectors. -/
theorem cross_normal_hasSum
    (h : ∀ s t, inner ℝ (A (tiltVector s)) (B (tiltVector t)) = Real.exp (s*(ρ*t)))
    (f g : LineL2) :
    HasSum (fun n => ρ^n * gaussianSeries f n * gaussianSeries g n) (inner ℝ (A f) (B g)) := by
  have hs := lp.hasSum_inner (𝕜 := ℝ) (gaussianSeries (adjoint B (A f))) (gaussianSeries g)
  rw [LinearIsometry.inner_map_map,adjoint_inner_left] at hs
  apply hs.congr_fun
  intro n
  have he : gaussianSeries (adjoint B (A f)) n = ρ^n*gaussianSeries f n :=
    congrFun (cross_normal_series h f) n
  rw [RCLike.inner_apply,conj_trivial,he,mul_comm]

end
end V8.RealModel
