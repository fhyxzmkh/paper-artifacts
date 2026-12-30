import Paper.FiniteRiskC2_512_256_pairChecksLower

open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 65536

namespace Paper
open ScalarRisk

theorem c2Chunk_512_256_pair_0 :
    floorCountUpperRangeShared 512 12488179 10330305 (10^22) 160 (10^11) (10^11) 3592118002 0 64 c2Grid_512_256_pair = true := by
  decide +kernel

theorem c2Chunk_512_256_pair_64 :
    floorCountUpperRangeShared 512 12488179 10330305 (10^22) 160 (10^11) (10^11) 3592118002 64 64 c2Grid_512_256_pair = true := by
  decide +kernel

theorem c2Chunk_512_256_pair_128 :
    floorCountUpperRangeShared 512 12488179 10330305 (10^22) 160 (10^11) (10^11) 3592118002 128 64 c2Grid_512_256_pair = true := by
  decide +kernel

theorem c2Chunk_512_256_pair_192 :
    floorCountUpperRangeShared 512 12488179 10330305 (10^22) 160 (10^11) (10^11) 3592118002 192 64 c2Grid_512_256_pair = true := by
  decide +kernel

theorem c2Chunk_512_256_pair_256 :
    floorCountUpperRangeShared 512 12488179 10330305 (10^22) 160 (10^11) (10^11) 3592118002 256 1 c2Grid_512_256_pair = true := by
  decide +kernel

end Paper

