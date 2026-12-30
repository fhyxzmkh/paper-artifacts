import Paper.Table3CertifiedMask
import Paper.Table3Witness8

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

namespace Paper

private theorem table3H8_residual_check :
    (753 : ℤ) * 5000 * table3ResidualL1Numer 256 8 table3H8Corrections ≤
      (1039 : ℤ) * 2 * (7 * (table3DensityScale 256 8 : ℤ) * 2^256) := by
  decide +kernel

theorem table3H8_mask : Table3Repair 256 8 1039 5000 table3H8Corrections := by
  apply table3Repair_of_check (KN := 753) (KD := 2) (by decide) (by decide)
    table3H8_bounds_check table3H8_moment_check (by decide) (by decide) (by norm_num)
  · norm_num
  · exact table3H8_residual_check

end Paper
