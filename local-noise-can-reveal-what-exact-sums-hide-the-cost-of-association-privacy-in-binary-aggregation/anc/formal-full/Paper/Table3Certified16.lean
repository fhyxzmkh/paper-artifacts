import Paper.Table3CertifiedMask
import Paper.Table3Witness16

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

namespace Paper

private theorem table3H16_residual_check :
    (404 : ℤ) * 64 * table3ResidualL1Numer 512 16 table3H16Corrections ≤
      (1 : ℤ) * 1 * (7 * (table3DensityScale 512 16 : ℤ) * 2^512) := by
  decide +kernel

theorem table3H16_mask : Table3Repair 512 16 1 64 table3H16Corrections := by
  apply table3Repair_of_check (KN := 404) (KD := 1) (by decide) (by decide)
    table3H16_bounds_check table3H16_moment_check (by decide) (by decide) (by norm_num)
  · exact (table3_product_density_upper (by decide : 0 < 512)).trans (by norm_num)
  · exact table3H16_residual_check

end Paper
