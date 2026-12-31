import V8Math.SiteClip
import V8Math.CapLower

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem cap_upper : CapUpperClaim := by
  intro n ε hlo hhi hsize μ hμ P hb
  have hp : PilotBand n ε := ⟨hlo,hhi,hsize⟩
  let _ := hb.1
  obtain ⟨h,hh,hm⟩ := hb.center_shape hp.pos hp.unit.2
  rw [clippedSiteMSE_eq hp hh hm]
  exact splitLoss_upper hp hh hμ

theorem cap_statement : CapStatement := cap_assemble cap_upper cap_lower

end
end V8.RealModel
