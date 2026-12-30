import Paper.FiniteRiskChunkedRows

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

namespace Paper

open ScalarRisk

theorem iid512T64_checked_chunk_0 : endpointUpperChunk 512 507073 476351 (10^10) (10^9) 162470487 0 64 = true := by
  decide +kernel

theorem iid512T64_checked_chunk_64 : endpointUpperChunk 512 507073 476351 (10^10) (10^9) 162470487 64 64 = true := by
  decide +kernel

theorem iid512T64_checked_chunk_128 : endpointUpperChunk 512 507073 476351 (10^10) (10^9) 162470487 128 64 = true := by
  decide +kernel

theorem iid512T64_checked_chunk_192 : endpointUpperChunk 512 507073 476351 (10^10) (10^9) 162470487 192 64 = true := by
  decide +kernel

theorem iid512T64_checked_chunk_256 : endpointUpperChunk 512 507073 476351 (10^10) (10^9) 162470487 256 1 = true := by
  decide +kernel



end Paper
