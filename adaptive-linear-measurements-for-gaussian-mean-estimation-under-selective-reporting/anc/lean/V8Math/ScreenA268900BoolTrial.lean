import V8Math.ScreenGridCheckedList
import V8Math.ScreenNearbyTable
import V8Math.ScreenGain150Cap138

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 50000000
namespace V8.RealModel.ScreenGrid

def screenA268900BoolTrial : List CellEndpoint := [
  ⟨6942344,8000000⟩,
  ⟨6743836,7095864⟩,
  ⟨6625070,6901605⟩,
  ⟨6539552,6785493⟩,
  ⟨6472473,6701938⟩,
  ⟨6417168,6636433⟩,
  ⟨6370050,6582448⟩,
  ⟨6328963,6536471⟩,
  ⟨6292510,6496392⟩,
  ⟨6259729,6460842⟩,
  ⟨6229934,6428882⟩,
  ⟨6202613,6399840⟩,
  ⟨6177379,6373215⟩,
  ⟨6153928,6348629⟩,
  ⟨6132019,6325784⟩,
  ⟨6111457,6304445⟩,
  ⟨6092081,6284421⟩,
  ⟨6073760,6265556⟩,
  ⟨6056380,6247720⟩,
  ⟨6039849,6230803⟩,
  ⟨6024084,6214714⟩,
  ⟨6009016,6199373⟩,
  ⟨5994584,6184712⟩,
  ⟨5980735,6170671⟩,
  ⟨5967424,6157200⟩,
  ⟨5954607,6144252⟩,
  ⟨5942250,6131788⟩,
  ⟨5930319,6119771⟩,
  ⟨5918785,6108170⟩,
  ⟨5907622,6096956⟩,
  ⟨5896805,6086104⟩,
  ⟨5886315,6075590⟩
]

theorem screenA268900BoolTrial_checked :
    checkCells cachedTailMicros gain150Cap138 210000 150 138 2000000 0 screenA268900BoolTrial=true := by
  decide +kernel

end V8.RealModel.ScreenGrid