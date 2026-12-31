import V8Math.EdgeTransport
import V8Math.SmoothPair

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Edge

variable (p : Edge)

def s := 1/p.B
def u := √(1-p.s^2)*(p.h-p.β)
def η (N n l : ℕ) := 2^67 * effective N n l p.B * p.ε^2 * phi p.B / p.B^5

theorem s_mem : p.s ∈ Ioc (0:ℝ) (1/2) :=
  ⟨div_pos zero_lt_one p.bp,(div_le_iff₀ p.bp).mpr (by linarith [p.big])⟩

theorem η_nn (N n l : ℕ) : 0 ≤ p.η N n l := by
  have hn := effective_nonneg N n l (show 1 ≤ p.B by linarith [p.big])
  have hp := p.bp
  have ht := phi_pos p.B
  unfold η
  positivity

theorem u_bound : |p.u| ≤ 1 := by
  have ht : √(1-p.s^2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  rw [u,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  apply (mul_le_of_le_one_left (abs_nonneg _) ht).trans
  exact (abs_sub _ _).trans (by rw [abs_of_pos p.hp];linarith [p.hε,p.eu,p.β_bound])

theorem adaptive_bound (N n l : ℕ) :
    adaptiveCost n N l p.ν p.s p.Δ ≤ ENNReal.ofReal (p.η N n l) := by
  have hb : 2 ≤ p.B := by linarith [p.big]
  have hp := p.bp
  have hn := effective_nonneg N n l (show 1 ≤ p.B by linarith)
  have ht := phi_pos p.B
  have hu := (le_add_of_nonneg_left (sq_nonneg p.β)).trans p.sharp_cost
  have hi : Integrable p.cost (gaussianReal 0 p.ν) := p.cost_int
  refine (adaptiveCost_majorant hb hi (fun _ => le_rfl)).trans (ENNReal.ofReal_le_ofReal ?_)
  apply (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 1229000/p.s^2*effective N n l p.B)).trans
  rw [s,η]
  field_simp
  have hx : 0 ≤ effective N n l p.B*p.ε^2 := by positivity
  linarith only [hx]

theorem pair {S : Type} [MeasurableSpace S] {N n l : ℕ} (d : LinearPolicy (Fin N) n S)
    (P : Measure S) [IsProbabilityMeasure P] (θ : ℝ) (hd : d.InBatches l) :
    HardPair d P (smoothedObservation p.ν θ p.s 0) (smoothedObservation p.ν θ p.s p.Δ)
      (smoothedObservation p.ν θ p.s (reverseShift p.Δ)) θ p.u p.ε (p.η N n l) :=
  smooth_pair d P θ hd p.Δ_map p.Δ_cont.measurable p.X_band p.X_mean
    ⟨p.ep,by linarith [p.eu]⟩ (show 1/2 ≤ p.v by linarith [p.vl]) p.s_mem (p.adaptive_bound _ _ _)

end Edge

end
end V8.RealModel
