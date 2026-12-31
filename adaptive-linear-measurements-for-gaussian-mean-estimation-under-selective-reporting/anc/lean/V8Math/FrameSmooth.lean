import V8Math.FrameFlow

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype κ] (B : κ → ι → ℝ) (u : ι → HeatDatum)

variable [Fintype ι]

theorem frameProduct_eq (t : ℝ) (x : κ → ℝ) :
    frameProduct B u (t,x) =
      ∏ i, angleHeat (√(leverage B i)) (u i).f t (axisArg B i x) ^ leverage B i := by
  rw [frameProduct,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [Real.rpow_def_of_pos (angleHeat_pos _ _ _ _),mul_comm (Real.log _)]
  rfl

def frameIntegrand (f : ι → ℝ → ℝ) (x : κ → ℝ) :=
  ∏ i, f i (axisArg B i x) ^ leverage B i

def frameMajorant (f : ι → ℝ → ℝ) :=
  ∏ i, (∫ y, f i (√(leverage B i)*y) ∂standardG) ^ leverage B i

theorem frameMean_zero :
    frameMean B u 0 = ∫ x, frameIntegrand B (fun i => (u i).f) x ∂gaussianRows κ := by
  simp only [frameMean,frameProduct_eq,angleHeat_zero,frameIntegrand]

theorem frameMean_final : frameMean B u (π/2) = frameMajorant B (fun i => (u i).f) := by
  simp only [frameMean,frameProduct_eq,angleHeat_final,integral_const,probReal_univ,one_smul,
    frameMajorant]

theorem gaussian_frame_smooth (ho : OrthoRows B) :
    (∫ x, frameIntegrand B (fun i => (u i).f) x ∂gaussianRows κ) ≤
      frameMajorant B (fun i => (u i).f) := by
  rw [← frameMean_zero,← frameMean_final]
  have hp : 0 ≤ π/2 := by positivity
  exact frameMean_mono B u ho ⟨le_rfl,hp⟩ ⟨hp,le_rfl⟩ hp

end
end V8.RealModel
