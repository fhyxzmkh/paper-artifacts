import V8Math.DiskFlux
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Topology Interval

def angleIntegral (f : ℝ → ℝ) := ∫ θ in (-π)..π, f θ

theorem angleIntegral_eq (f : ℝ → ℝ) : angleIntegral f = ∫ θ in Ioo (-π) π, f θ := by
  rw [angleIntegral,intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo]

theorem angleIntegral_cont {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun x => angleIntegral (f x)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf _ _

theorem angleIntegral_deriv {f g : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (hd : ∀ r θ, HasDerivAt (fun x => f x θ) (g r θ) r) (r : ℝ) :
    HasDerivAt (fun x => angleIntegral (f x)) (angleIntegral (g r)) r := by
  let s := Icc (r-1) (r+1)
  have hs : s ∈ 𝓝 r := Icc_mem_nhds (by linarith) (by linarith)
  have hc : IsCompact (s ×ˢ uIcc (-π) π) := isCompact_Icc.prod isCompact_uIcc
  obtain ⟨C,hC⟩ := hc.bddAbove_image hg.norm.continuousOn
  have h1 (x : ℝ) : Continuous (f x) := hf.comp (continuous_const.prodMk continuous_id)
  have h2 (x : ℝ) : Continuous (g x) := hg.comp (continuous_const.prodMk continuous_id)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := g) (μ := volume) (a := -π) (b := π) (bound := fun _ => C)
    hs (Eventually.of_forall fun x => (h1 x).aestronglyMeasurable)
    ((h1 r).intervalIntegrable _ _) (h2 r).aestronglyMeasurable ?_
    intervalIntegrable_const (ae_of_all _ fun θ _ x _ => hd x θ)).2
  apply ae_of_all
  intro θ hθ x hx
  exact hC ⟨(x,θ),⟨hx,uIoc_subset_uIcc hθ⟩,rfl⟩

theorem integral_angle_periodic {f g : ℝ → ℝ} (hg : Continuous g)
    (hd : ∀ θ, HasDerivAt f (g θ) θ) (he : f π = f (-π)) :
    angleIntegral g = 0 := by
  rw [angleIntegral,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ => hd θ) (hg.intervalIntegrable _ _),he,sub_self]

end
end V8.RealModel
