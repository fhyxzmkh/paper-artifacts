import Paper.FiniteRiskIid1024T64Grid
import Paper.FiniteRiskFloorSharedRows

set_option autoImplicit false

namespace Paper

open ScalarRisk

theorem iid1024T64_upper_of_floorChunk {i l : ℕ} (hil : i+l ≤ 1025)
    (hChunk : floorCountUpperRangeShared 1024 507073 476351 (10^18) 120
      (10^10) (10^9) 112403680 i l iid1024T64Grid = true)
    (r : Fin 1025) (hLo : i ≤ r.val) (hHi : r.val < i+l) :
    integralEndpointRisk 1024 507073 476351 (10^10) r * (10^9 : ℕ) ≤
      (112403680 : ℤ) * (((507073+476351 : ℕ) : ℤ)^1024 * ((1024 : ℤ)*(10^10 : ℕ))^2) := by
  have hRaw : floorCountUpperRange 1024 507073 476351 (10^18) 120
      (10^10) (10^9) 112403680 i l iid1024T64Grid = true := by
    rwa [floorCountUpperRangeShared_eq 1024 507073 476351 (10^18) 120
      (10^10) (10^9) 112403680 i l iid1024T64Grid hil] at hChunk
  have hBound := exactGridRisk_upper_of_floorRange (by decide) (by decide)
    (by decide) (by decide) iid1024T64Grid_exact iid1024T64Grid_in_scale hRaw r hLo hHi
  rw [iid1024T64Grid_eq, endpointRiskRow_eq] at hBound
  exact hBound

end Paper