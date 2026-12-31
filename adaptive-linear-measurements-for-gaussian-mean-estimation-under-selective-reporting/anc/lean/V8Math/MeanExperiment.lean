import V8Math.SeedMean
import V8Math.SignBudget

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem smooth_standard {s : ℝ} (hs : s ∈ Ioc (0:ℝ) (1/2)) (θ : ℝ) :
    smoothedObservation 1 θ s 0 = gaussianReal θ 1 := by
  have hh : √(1-s^2)^2+s^2 = 1 := by
    rw [Real.sq_sqrt (by nlinarith [hs.1,hs.2])]
    ring
  have he : gaussianChannel (√(1-s^2)) s (gaussianReal 0 1) = standardG :=
    (planeMix_preserving hh).map_eq
  rw [smooth_ref,he,standardG,gaussianReal_map_add_const,zero_add]

namespace QueryStrategy

variable {N m : ℕ} (q : QueryStrategy N m) {L ε s : ℝ}

def localOutput (L : ℝ) (z : q.seed.space × (Fin N → ℝ)) := windowClip L (q.output z)
def localMean (L : ℝ) := seedMean q.seed.law (q.localOutput L)

theorem localOutput_meas (L : ℝ) : Measurable (q.localOutput L) :=
  (windowClip_meas _).comp q.output_meas

theorem localOutput_bound (hL : 0 ≤ L) : UniformBound (q.localOutput L) :=
  ⟨L,hL,fun _ => windowClip_abs hL _⟩

theorem localMean_meas (L : ℝ) : Measurable (q.localMean L) :=
  seedMean_meas (q.localOutput_meas _) _

theorem localMean_bdd (hL : 0 ≤ L) : UniformBound (q.localMean L) :=
  seedMean_bdd (q.localOutput_meas _) (q.localOutput_bound hL) _

theorem localMean_le (hL : 0 ≤ L) (θ : ℝ) :
    (∫ x, (q.localMean L x-θ)^2 ∂normalSample N θ) ≤ q.localRisk L θ (gaussianReal θ 1) := by
  have hm : Measurable (fun x => (windowClip L (q.action x)-θ)^2) :=
    (((windowClip_meas _).comp q.action_meas).sub_const _).pow_const 2
  rw [localRisk,recordLaw,LinearPolicy.iidLaw,integral_map q.policy.transcript_meas.aemeasurable
    hm.aestronglyMeasurable]
  exact seedMean_loss (q.localOutput_meas _) (q.localOutput_bound hL) θ _

theorem mean_experiment (he : ε ∈ Ioc (0:ℝ) (1/2)) (hm : 0 < m)
    (hs : s ∈ Ioc (0:ℝ) (1/2)) {θ : ℝ}
    (hL : |θ|+|√(1-s^2)*(ε*capBiasUnit)| ≤ L) (hl : L ≤ 1) :
    (∫ x, (q.localMean L x-θ)^2 ∂normalSample N θ) + (1-s^2)*(ε*capBiasUnit)^2 ≤
      q.risk ε + 4*L^2*√(2^28*m*ε^2/s^2) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  change m = k+1 at hk
  have hc : BatchCalendar q.policy (k+1) := by rw [← hk];exact BatchCalendar.everyRow q.policy
  have hh := sign_pair q.policy q.seed.law θ hc.inBatches he
    (show ε ∈ Ioc (0:ℝ) ε from ⟨he.1,le_rfl⟩) hs
  have ht := q.local_bound hh (by positivity) hL hl
  rw [smooth_standard hs,mul_pow,Real.sq_sqrt (by nlinarith [hs.1,hs.2])] at ht
  have hp := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans hL
  exact le_trans (add_le_add (q.localMean_le hp θ) le_rfl) ht

end QueryStrategy

end
end V8.RealModel
