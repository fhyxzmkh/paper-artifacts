import Paper.GaussianThirdRows
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Paper

private theorem gaussianCubicPreconditioner_det_ne_zero (i : Fin 4) :
    Matrix.det (gaussianCubicPreconditioner i) ≠ 0 := by
  fin_cases i <;> decide +kernel

/-- The real linear map of each rational preconditioner in the cubic certificates is bijective. -/
theorem gaussianCubicPreconditioner_bijective (i : Fin 4) :
    Function.Bijective (matrixContinuousLinearMap (gaussianCubicRealPreconditioner i)) := by
  let A : _root_.Matrix (Fin 4) (Fin 4) ℚ := gaussianCubicPreconditioner i
  let AReal := (algebraMap ℚ ℝ).mapMatrix A
  have hQ : A.det ≠ 0 := gaussianCubicPreconditioner_det_ne_zero i
  have hR : AReal.det ≠ 0 := by
    change ((algebraMap ℚ ℝ).mapMatrix A).det ≠ 0
    rw [← RingHom.map_det]
    intro hZero
    exact hQ ((algebraMap ℚ ℝ).injective (hZero.trans (map_zero (algebraMap ℚ ℝ)).symm))
  let B := matrixContinuousLinearMap (gaussianCubicRealPreconditioner i)
  have hB : (B : (Fin 4 → ℝ) → (Fin 4 → ℝ)) = AReal.mulVec := by
    funext x j
    rw [show B x j = _ from matrixContinuousLinearMap_apply _ _ _]
    rfl
  have hinj : Function.Injective B := by
    rw [hB]
    exact Matrix.mulVec_injective_of_det_ne_zero hR
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := B.toLinearMap)).mp hinj⟩

end Paper
