import V8Math.ProjectedRiskPotential
import V8Math.ProjectedBinaryTangent
import V8Math.ProxyMatrix
import V8Math.FixedPrior

open Real MeasureTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace V8.RealModel.TailBridge
noncomputable section

/-- Equal-prior endpoint loss divided by the squared distance of an endpoint from zero. -/
def projectedNormalizedRisk {I J : Type} [Fintype I] (b : TailBridge)
    (B : J → I → ℝ) (w : (J → ℝ) → ℝ) :=
  ((∫ x, (w (observeRows B x)-1)^2 ∂repetitions I (b.law 1)) +
    (∫ x, (w (observeRows B x)+1)^2 ∂repetitions I (b.law (-1))))/2

theorem projected_scaled_binary_risk {I J : Type} [Fintype I] (b : TailBridge)
    (B : J → I → ℝ) (w : (J → ℝ) → ℝ) :
    (squareRisk (b.law 1) b.h (fixedOutput B (fun u => b.h*w u)) +
      squareRisk (b.law (-1)) (-b.h) (fixedOutput B (fun u => b.h*w u)))/2 =
      b.h^2*b.projectedNormalizedRisk B w := by
  unfold squareRisk fixedOutput projectedNormalizedRisk observeRows
  have h (u : ℝ) : (b.h*u-b.h)^2 = b.h^2*(u-1)^2 := by ring
  have h' (u : ℝ) : (b.h*u - -b.h)^2 = b.h^2*(u+1)^2 := by ring
  simp_rw [h,h',integral_const_mul]
  ring

/-- The binary gain formula instantiated on the explicit normalized TailBridge path. -/
theorem Safe.projected_binary_gain {I J : Type} [Fintype I] [Fintype J]
    {b : TailBridge} {l : ℝ} (hs : b.Safe l) (ht : b.h ≤ b.t)
    {B : J → I → ℝ} (ho : OrthoRows B) {w : (J → ℝ) → ℝ} (mw : Measurable w)
    (hw : ∀ x, w x ∈ Icc (-1:ℝ) 1) :
    1-b.projectedNormalizedRisk B w =
      (∫ a in (-1:ℝ)..1, ∫ x,
        projectedBinaryGainIntegrand a (b.projectedRiskPotential (Fintype.card J) a)
          (b.projectedRiskShift (Fintype.card J) a) (w (observeRows B x))
          (b.path.representative (gramEntry B) a x) ∂repetitions I (b.law a))/2 := by
  exact (hs.regular ht).projected_binary_gain (gram_represents ho)
    (hs.projected_risk_shift_continuous _) (hs.projected_risk_potential_deriv _)
    (hs.projected_risk_potential_neg_one _) (b.projected_risk_potential_one _) mw hw

end
end V8.RealModel.TailBridge
