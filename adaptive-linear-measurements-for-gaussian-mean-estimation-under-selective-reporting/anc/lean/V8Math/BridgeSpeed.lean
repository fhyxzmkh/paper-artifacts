import V8Math.BridgeFlux
import V8Math.DecayParts

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

theorem flux_decay {a : ℝ} (ha : |a| ≤ 2) : ∃ K, DecayBound K (b.flux a) := by
  obtain ⟨K,hK⟩ := b.uniform_flow
  refine ⟨K,fun x => ?_⟩
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
    exact (hK a ha).upper (b.flow_meas a) x
  rw [abs_of_nonpos h,← neg_neg x,b.flux_neg]
  simpa only [neg_neg,flux] using (hK (-a) (by rwa [abs_neg])).upper (b.flow_meas (-a)) (-x)

theorem flux_decay_deriv {a : ℝ} (ha : |a| ≤ 2) :
    DecayDerivative (b.flux a) (fun x => -(b.flow a x)) := by
  obtain ⟨K,hK⟩ := b.uniform_flow
  refine ⟨b.flux_cont a,(b.flow_meas a).neg,fun x => (b.flux_deriv a x).hasDerivWithinAt,
    ae_of_all _ (b.flux_deriv a),K,fun x => ?_⟩
  rw [abs_neg]
  exact hK a ha x

theorem flux_ibp {a : ℝ} (ha : |a| ≤ 2) (n : ℕ) :
    (n+1:ℝ)*(∫ x, x^n*b.flux a x) = ∫ x, x^(n+1)*b.flow a x := by
  obtain ⟨K,hK⟩ := b.uniform_flow
  obtain ⟨C,hC⟩ := b.flux_decay ha
  exact decay_parts hC (hK a ha) (b.flux_cont a).measurable (b.flow_meas a)
    (b.flux_deriv a) n

theorem flux_zero {a : ℝ} (ha : |a| ≤ 2) : (∫ x, b.flux a x) = 0 := by
  simpa [b.flow_first a] using b.flux_ibp ha 0

theorem flux_second {a : ℝ} (ha : |a| ≤ 2) :
    (∫ x, x*b.flux a x) = (∫ x, x^2*b.flow a x)/2 := by
  have h := b.flux_ibp ha 1
  norm_num at h
  linarith

end TailBridge

end
end V8.RealModel
