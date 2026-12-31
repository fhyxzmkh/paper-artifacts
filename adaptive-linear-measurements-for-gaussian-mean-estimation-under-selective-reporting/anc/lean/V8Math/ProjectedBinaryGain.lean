import V8Math.ProjectedGainClosedPath
import V8Math.ProjectedPathFTC
import V8Math.ProjectedGainCoordinates

open Real MeasureTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace V8.RealModel
noncomputable section

/-- The normalized binary gain integrand with the score of the measured rows. -/
def projectedBinaryGainIntegrand (θ ψ y w S : ℝ) :=
  projectedActionGainDerivative θ ψ y w + projectedGain θ ψ w * S

/-- The expected-score derivative for any measurable action in the closed posterior interval. -/
theorem ScorePath.Regular.projected_gain_closed_deriv {I J : Type} [Fintype I]
    {q : ScorePath} (hq : q.Regular) {a : ℝ} (ha : a ∈ pathInterval)
    {B : J → I → ℝ} {C : I → I → ℝ} (hc : Represents B C)
    {ψ y : ℝ → ℝ} (hy : Continuous y) (hψ : ∀ t, HasDerivAt ψ (y t) t)
    {w : (J → ℝ) → ℝ} (mw : Measurable w) (hw : ∀ x, w x ∈ Icc (-1:ℝ) 1) :
    HasDerivWithinAt
      (q.test B (fun t x => projectedGain (projectedGainParameterClip t) (ψ t) (w x)))
      (∫ x, projectedBinaryGainIntegrand a (ψ a) (y a) (w (observeRows B x))
        (q.representative C a x) ∂repetitions I (q.law a)) pathInterval a := by
  let f (t : ℝ) (x : J → ℝ) := projectedGain (projectedGainParameterClip t) (ψ t) (w x)
  let g (x : J → ℝ) := projectedActionGainDerivative a (ψ a) (y a) (w x)
  obtain ⟨hb, hg⟩ := projected_gain_closed_bounded_path ha hy hψ mw hw
  let _ := hq.prob a ha
  have hi : Integrable (fun x => g (observeRows B x)) (repetitions I (q.law a)) :=
    (hg.comp _).integrable (hb.slope.comp (observeRows_meas B))
  have hj : Integrable (fun x => f a (observeRows B x)*q.representative C a x)
      (repetitions I (q.law a)) :=
    ((hb.test_bound.comp _).two ((hb.meas a).comp (observeRows_meas B))).integrable_mul (hq.lp ha C)
  have hclip : projectedGainParameterClip a = a :=
    projected_gain_parameter_clip_eq ⟨by linarith only [ha.1], by linarith only [ha.2]⟩
  have he :
      (∫ x, projectedBinaryGainIntegrand a (ψ a) (y a) (w (observeRows B x))
        (q.representative C a x) ∂repetitions I (q.law a)) =
      (∫ x, g (observeRows B x) ∂repetitions I (q.law a)) +
        ∫ x, f a (observeRows B x)*q.representative C a x ∂repetitions I (q.law a) := by
    rw [← integral_add hi hj]
    simp only [f, g, hclip, projectedBinaryGainIntegrand]
  rw [he]
  exact hq.derivative ha hc hb hg

/-- The integrated binary gain identity for every measurable decoder taking values in [-1,1]. -/
theorem ScorePath.Regular.projected_binary_gain_with_integrability {I J : Type} [Fintype I]
    {q : ScorePath} (hq : q.Regular)
    {B : J → I → ℝ} {C : I → I → ℝ} (hc : Represents B C)
    {ψ y : ℝ → ℝ} (hy : Continuous y) (hψ : ∀ a, HasDerivAt ψ (y a) a)
    (hψneg : ψ (-1) = 0) (hψpos : ψ 1 = 0)
    {w : (J → ℝ) → ℝ} (mw : Measurable w) (hw : ∀ x, w x ∈ Icc (-1:ℝ) 1) :
    IntervalIntegrable (fun a => ∫ x,
      projectedBinaryGainIntegrand a (ψ a) (y a) (w (observeRows B x))
        (q.representative C a x) ∂repetitions I (q.law a)) volume (-1) 1 ∧
    (1 - ((∫ x, (w (observeRows B x)-1)^2 ∂repetitions I (q.law 1)) +
      (∫ x, (w (observeRows B x)+1)^2 ∂repetitions I (q.law (-1))))/2 =
      (∫ a in (-1:ℝ)..1, ∫ x,
        projectedBinaryGainIntegrand a (ψ a) (y a) (w (observeRows B x))
          (q.representative C a x) ∂repetitions I (q.law a))/2) := by
  let f (a : ℝ) (x : J → ℝ) := projectedGain (projectedGainParameterClip a) (ψ a) (w x)
  let g (a : ℝ) (x : J → ℝ) := projectedActionGainDerivative a (ψ a) (y a) (w x)
  let D (a : ℝ) := ∫ x, projectedBinaryGainIntegrand a (ψ a) (y a) (w (observeRows B x))
    (q.representative C a x) ∂repetitions I (q.law a)
  have hb (a : ℝ) (ha : a ∈ pathInterval) : BoundedPath a f (g a) :=
    (projected_gain_closed_bounded_path ha hy hψ mw hw).1
  have hD (a : ℝ) (ha : a ∈ pathInterval) :
      HasDerivWithinAt (q.test B f) (D a) pathInterval a :=
    hq.projected_gain_closed_deriv ha hc hy hψ mw hw
  obtain ⟨hi,hint⟩ := hq.test_integral_deriv_with_integrability B hb hD
  let _ := hq.prob 1 (by norm_num [pathInterval])
  let _ := hq.prob (-1) (by norm_num [pathInterval])
  have hpay := projected_gain_payoff (P := repetitions I (q.law 1))
    (Q := repetitions I (q.law (-1))) (mw.comp (observeRows_meas B))
    (fun x => hw (observeRows B x))
  have hc₁ : projectedGainParameterClip 1 = 1 := projected_gain_parameter_clip_eq (by norm_num)
  have hcneg : projectedGainParameterClip (-1) = -1 := projected_gain_parameter_clip_eq (by norm_num)
  have he₁ : (∫ x, projectedGain 1 0 (w (observeRows B x)) ∂repetitions I (q.law 1)) =
      q.test B f 1 := by simp only [ScorePath.test, f, hψpos, hc₁]
  have heneg : (∫ x, projectedGain (-1) 0 (w (observeRows B x)) ∂repetitions I (q.law (-1))) =
      q.test B f (-1) := by simp only [ScorePath.test, f, hψneg, hcneg]
  simp only [Function.comp_apply] at hpay
  rw [he₁, heneg, ← hint] at hpay
  exact ⟨hi,hpay⟩

theorem ScorePath.Regular.projected_binary_gain {I J : Type} [Fintype I]
    {q : ScorePath} (hq : q.Regular)
    {B : J → I → ℝ} {C : I → I → ℝ} (hc : Represents B C)
    {ψ y : ℝ → ℝ} (hy : Continuous y) (hψ : ∀ a, HasDerivAt ψ (y a) a)
    (hψneg : ψ (-1) = 0) (hψpos : ψ 1 = 0)
    {w : (J → ℝ) → ℝ} (mw : Measurable w) (hw : ∀ x, w x ∈ Icc (-1:ℝ) 1) :
    1 - ((∫ x, (w (observeRows B x)-1)^2 ∂repetitions I (q.law 1)) +
      (∫ x, (w (observeRows B x)+1)^2 ∂repetitions I (q.law (-1))))/2 =
      (∫ a in (-1:ℝ)..1, ∫ x,
        projectedBinaryGainIntegrand a (ψ a) (y a) (w (observeRows B x))
          (q.representative C a x) ∂repetitions I (q.law a))/2 :=
  (hq.projected_binary_gain_with_integrability hc hy hψ hψneg hψpos mw hw).2

end
end V8.RealModel
