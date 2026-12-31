import V8Math.PathDerivative
import V8Math.ProxyVariance

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real Classical
set_option autoImplicit false

namespace V8.RealModel
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {B : J → I → ℝ}

/-- The second moment of F.1's off-diagonal term $H$, with the exact factor $T$. -/
theorem projected_off_second_le {P : Measure ℝ} [IsProbabilityMeasure P]
    {ρ v : ℝ → ℝ} (ho : OrthoRows B) (hρ : CenterTerm P ρ) (hv : CenterTerm P v) :
    (∫ x, proxyOff (gramEntry B) ρ v x ^ 2 ∂repetitions I P) ≤
      (∑ i, leverage B i * (1 - leverage B i)) * proxyVariance P ρ v := by
  rw [← (gram_prices ho).2]
  exact proxy_off_bound _ hρ hv

/-- F.1's score identity for any bounded measurable function of the measured rows. -/
theorem projected_record_score {q : ScorePath} {a : ℝ} {g : (J → ℝ) → ℝ}
    (ho : OrthoRows B) (h : q.Regular) (ha : a ∈ pathInterval)
    (mg : Measurable g) (hg : UniformBound g) :
    HasDerivWithinAt (fun b => ∫ x, g (observeRows B x) ∂repetitions I (q.law b))
      (∫ x, g (observeRows B x) *
        (proxyDiagonal (gramEntry B) (q.score a) x -
          proxyOff (gramEntry B) (q.spatial a) (q.speed a) x)
        ∂repetitions I (q.law a)) pathInterval a :=
  h.record_score ha (gram_represents ho) mg hg

end
end V8.RealModel
