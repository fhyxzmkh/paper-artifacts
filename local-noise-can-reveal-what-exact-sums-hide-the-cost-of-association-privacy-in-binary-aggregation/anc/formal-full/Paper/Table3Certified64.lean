import Paper.Table3CertifiedMask
import Paper.Table3Witness64

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

namespace Paper

private theorem table3H64_residual_check :
    (404 : ℤ) * 67108864 * table3ResidualL1Numer 2048 64 table3H64Corrections ≤
      (1 : ℤ) * 1 * (7 * (table3DensityScale 2048 64 : ℤ) * 2^2048) := by
  decide +kernel

theorem table3H64_mask : Table3Repair 2048 64 1 67108864 table3H64Corrections := by
  apply table3Repair_of_check (KN := 404) (KD := 1) (by decide) (by decide)
    table3H64_bounds_check table3H64_moment_check (by decide) (by decide) (by norm_num)
  · exact (table3_product_density_upper (by decide : 0 < 2048)).trans (by norm_num)
  · exact table3H64_residual_check

end Paper
