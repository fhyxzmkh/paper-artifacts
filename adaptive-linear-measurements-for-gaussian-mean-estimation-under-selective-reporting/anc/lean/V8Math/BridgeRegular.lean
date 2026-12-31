import V8Math.BridgeScore
import V8Math.BridgeSpeed
import V8Math.DesignTarget

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

def path : ScorePath := ⟨b.law,b.pdf,b.score,b.space,b.speed⟩

variable {b} {a l : ℝ} (hs : b.Safe l)

include hs

theorem Safe.speed_eq (ha : |a| ≤ 1) (x : ℝ) :
    b.speed a x*b.pdf a x = b.flux a x := div_mul_cancel₀ _ (hs.pdf_pos ha x).ne'

theorem Safe.mean_speed (ha : |a| ≤ 1) : (∫ x, b.speed a x ∂b.law a) = 0 := by
  have hh : (∫ x, b.speed a x ∂b.law a) = ∫ x, b.speed a x*b.pdf a x :=
    (hs.density ha).expect measurable_id (b.speed_meas a)
  simp_rw [hs.speed_eq ha] at hh
  exact hh.trans (b.flux_zero (by linarith : |a| ≤ 2))

theorem Safe.speed_cov (ha : |a| ≤ 1) :
    (∫ x, x*b.speed a x ∂b.law a) = (∫ x, x^2*b.score a x ∂b.law a)/2 := by
  have hm : Measurable (fun x => x*b.speed a x) := measurable_id.mul (b.speed_meas a)
  have hk : Measurable (fun x => x^2*b.score a x) :=
    (measurable_id.pow_const (2:ℕ)).mul (b.score_meas a)
  have h := (hs.density ha).expect measurable_id hm
  have g := (hs.density ha).expect measurable_id hk
  simp only [id_eq,mul_assoc,hs.speed_eq ha,hs.flow_eq ha] at h g
  rw [h,g,b.flux_second (by linarith : |a| ≤ 2)]

theorem Safe.spatial (ha : |a| ≤ 1) :
    SpatialField (b.pdf a) (b.score a) (b.space a) (b.speed a) := by
  refine ⟨hs.slide ha,fun d => ?_⟩
  have hh : |a| ≤ 2 := by linarith
  obtain ⟨K,hk⟩ := b.flux_decay hh
  have ht := (b.flux_decay_deriv hh).translate (hk.int (b.flux_cont a).measurable) d
  simp_rw [hs.speed_eq ha,neg_mul,mul_assoc d,hs.flow_eq ha]
  simpa only [mul_neg] using ht

theorem Safe.regular (ht : b.h ≤ b.t) : b.path.Regular := by
  have hh (z : ℝ) (hz : z ∈ pathInterval) : |z| ≤ 1 := abs_le.mpr hz
  exact ⟨fun z hz => hs.prob (hh z hz),fun z hz => hs.density (hh z hz),
    fun z hz => hs.motion (hh z hz),fun z hz => hs.spatial (hh z hz),
    fun z hz => ⟨b.score_meas _,hs.score_lp (hh z hz),hs.mean_score (hh z hz)⟩,
    fun z hz => ⟨b.space_meas _,hs.space_lp (hh z hz),hs.mean_space (hh z hz)⟩,
    fun z hz => ⟨b.speed_meas _,hs.speed_lp (hh z hz) ht,hs.mean_speed (hh z hz)⟩⟩

end TailBridge

end
end V8.RealModel
