import Paper.Table3CertifiedMask
import Paper.Table3Witness32

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

namespace Paper

private theorem table3H32_residual_check :
    (404 : ℤ) * 65536 * table3ResidualL1Numer 1024 32 table3H32Corrections ≤
      (5 : ℤ) * 1 * (7 * (table3DensityScale 1024 32 : ℤ) * 2^1024) := by
  decide +kernel

theorem table3H32_mask : Table3Repair 1024 32 5 65536 table3H32Corrections := by
  apply table3Repair_of_check (KN := 404) (KD := 1) (by decide) (by decide)
    table3H32_bounds_check table3H32_moment_check (by decide) (by decide) (by norm_num)
  · exact (table3_product_density_upper (by decide : 0 < 1024)).trans (by norm_num)
  · exact table3H32_residual_check

end Paper
