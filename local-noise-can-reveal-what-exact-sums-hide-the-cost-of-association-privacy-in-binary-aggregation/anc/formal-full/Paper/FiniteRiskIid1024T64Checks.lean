import Paper.FiniteRiskIid1024T64Core
import Paper.FiniteRiskIid1024T64Checks0
import Paper.FiniteRiskIid1024T64Checks192
import Paper.FiniteRiskIid1024T64Checks384

set_option autoImplicit false

namespace Paper

open ScalarRisk

theorem iid1024T64_checked_upper : Iid1024T64Upper := by
  intro r hr
  by_cases h0 : r.val < 64
  · exact iid1024T64_upper_of_dyadicRewardChunk iid1024T64_checked_chunk_0 r (by omega) (by omega)
  by_cases h64 : r.val < 128
  · exact iid1024T64_upper_of_dyadicRewardChunk iid1024T64_checked_chunk_64 r (by omega) (by omega)
  by_cases h128 : r.val < 192
  · exact iid1024T64_upper_of_dyadicRewardChunk iid1024T64_checked_chunk_128 r (by omega) (by omega)
  by_cases h192 : r.val < 256
  · exact iid1024T64_upper_of_dyadicRewardChunk iid1024T64_checked_chunk_192 r (by omega) (by omega)
  by_cases h256 : r.val < 320
  · exact iid1024T64_upper_of_dyadicRewardChunk iid1024T64_checked_chunk_256 r (by omega) (by omega)
  by_cases h320 : r.val < 384
  · exact iid1024T64_upper_of_dyadicRewardChunk iid1024T64_checked_chunk_320 r (by omega) (by omega)
  by_cases h384 : r.val < 448
  · exact iid1024T64_upper_of_dyadicRewardChunk iid1024T64_checked_chunk_384 r (by omega) (by omega)
  by_cases h448 : r.val < 512
  · exact iid1024T64_upper_of_dyadicRewardChunk iid1024T64_checked_chunk_448 r (by omega) (by omega)
  exact iid1024T64_upper_of_dyadicRewardChunk iid1024T64_checked_chunk_512 r (by omega) (by omega)

end Paper
