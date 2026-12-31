import V8Math.SmoothComparison

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open InformationTheory

variable {v : NNReal} {g : ℝ → ℝ} {Q : Measure ℝ} {s μ ε : ℝ}
    {S : Type} [MeasurableSpace S] {N n l : ℕ}

structure HardPair (d : LinearPolicy (Fin N) n S) (P : Measure S)
    (G A B : Measure ℝ) (θ u ε η : ℝ) : Prop where
  prob : IsProbabilityMeasure G
  plus : InBand (θ+u) ε A
  minus : InBand (θ-u) ε B
  acPlus : d.iidLaw P A ≪ d.iidLaw P G
  acMinus : d.iidLaw P B ≪ d.iidLaw P G
  klPlus : klDiv (d.iidLaw P G) (d.iidLaw P A) ≤ ENNReal.ofReal η
  klMinus : klDiv (d.iidLaw P G) (d.iidLaw P B) ≤ ENNReal.ofReal η

theorem smooth_pair (d : LinearPolicy (Fin N) n S) (P : Measure S)
    [IsProbabilityMeasure P] (θ : ℝ) (hd : d.InBatches l)
    (hg : MeasurePreserving (fun x => x+g x) (gaussianReal 0 v) Q)
    (mg : Measurable g) (hb : InBand μ ε Q) (hz : (∫ x, x ∂Q) = 0)
    (he : ε ∈ Ioc (0:ℝ) 1) (hv : 1/2 ≤ (v:ℝ)) (hs : s ∈ Ioc (0:ℝ) (1/2))
    {η : ℝ} (hη : adaptiveCost n N l v s g ≤ ENNReal.ofReal η) :
    HardPair d P (smoothedObservation v θ s 0) (smoothedObservation v θ s g)
      (smoothedObservation v θ s (reverseShift g)) θ (√(1-s^2)*μ) ε η := by
  obtain ⟨ha,ca,ka⟩ := smooth_compare d P θ hd hg mg hb hz he hv hs
  obtain ⟨hm,cm,km⟩ := smooth_compare d P θ hd (reverseShift_preserving hg)
    (reverseShift_meas mg) hb.reflect (reflect_center hz) he hv hs
  rw [reverseShift_cost mg] at km
  rw [mul_neg,← sub_eq_add_neg] at hm
  exact ⟨obs_prob _ _ _ measurable_const,ha,hm,ca,cm,ka.trans hη,km.trans hη⟩

theorem effective_nonneg (N n l : ℕ) {B : ℝ} (hb : 1 ≤ B) : 0 ≤ effective N n l B :=
  le_min (by positivity) (mul_nonneg (by positivity) (zero_le_one.trans (roundWeight_one _ hb)))

end
end V8.RealModel
