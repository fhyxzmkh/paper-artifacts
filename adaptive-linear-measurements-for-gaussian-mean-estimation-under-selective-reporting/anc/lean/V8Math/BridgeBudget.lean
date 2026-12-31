import V8Math.BridgeEnergy
import V8Math.BridgeSpaceBound

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

def mixed (l : ℝ) := 2*(2+b.h^2)*b.speedCost l

variable {b} {l ε w D δ r : ℝ} (hs : b.Safe l)
include hs

theorem Safe.budget (ht : b.h < b.t) (hw : w ∈ Ioc (0:ℝ) 1)
    (hi : b.info l ≤ D) (hm : b.mixed l ≤ w*D) : b.path.Budget w D := by
  have hi' (a : ℝ) (ha : a ∈ pathInterval) := (hs.info_bound (abs_le.mpr ha)).trans hi
  refine ⟨hw,(integral_nonneg (fun _ => sq_nonneg _)).trans
    (hi' 0 ⟨by norm_num,by norm_num⟩),hi',?_⟩
  intro a ha
  have hh := abs_le.mpr ha
  exact (hs.variance hh ht.le).trans ((mul_le_mul_of_nonneg_left (hs.speed_bound hh ht)
    (by positivity : 0 ≤ 2*(2+b.h^2))).trans hm)

theorem Safe.fixed (ht : b.h < b.t) (h1 : b.h ≤ 1) (hc : b.Calibrated ε)
    (hw : w ∈ Ioc (0:ℝ) 1) (hi : b.info l ≤ D) (hm : b.mixed l ≤ w*D) (N m : ℕ) :
    b.h^2*(1-D*m) ≤ fixedMinimax N m ε :=
  (hs.budget ht hw hi hm).fixed (hs.regular ht.le) N m ⟨b.hp,h1⟩ (hs.bands hc).1 (hs.bands hc).2

theorem Safe.spread {I : Type} [Fintype I] {m : ℕ}
    (ht : b.h < b.t) (h1 : b.h ≤ 1) (hc : b.Calibrated ε)
    (hw : w ∈ Ioc (0:ℝ) 1) (hi : b.info l ≤ D) (hm : b.mixed l ≤ w*D) (hp : 0 < D)
    (hr : 0 ≤ r) (hrw : r ≤ w⁻¹-1)
    (seed : QuerySeed) (plan : LinearPlan I (Fin m) seed.space)
    (hd : AllowedPlan noConstraint false plan) (hδ : sSup (planLosses seed plan ε) ≤ δ^2) :
    (1-(δ/b.h)^2)/D ≤ meanSpread seed plan r :=
  (hs.budget ht hw hi hm).spread (hs.regular ht.le) ⟨b.hp,h1⟩ (hs.bands hc).1 (hs.bands hc).2
    seed plan hd hδ hp hr hrw

end TailBridge

end
end V8.RealModel
