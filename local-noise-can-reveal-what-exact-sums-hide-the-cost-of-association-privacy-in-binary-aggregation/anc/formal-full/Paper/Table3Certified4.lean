import Paper.Table3CertifiedMask
import Paper.Table3Witness4

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

namespace Paper

private theorem table3H4_residual_check :
    (404 : ℤ) * 100 * table3ResidualL1Numer 128 4 table3H4Corrections ≤
      (193 : ℤ) * 1 * (7 * (table3DensityScale 128 4 : ℤ) * 2^128) := by
  decide +kernel

theorem table3H4_mask : Table3Repair 128 4 193 100 table3H4Corrections := by
  apply table3Repair_of_check (KN := 404) (KD := 1) (by decide) (by decide)
    table3H4_bounds_check table3H4_moment_check (by decide) (by decide) (by norm_num)
  · exact (table3_product_density_upper (by decide : 0 < 128)).trans (by norm_num)
  · exact table3H4_residual_check

end Paper
