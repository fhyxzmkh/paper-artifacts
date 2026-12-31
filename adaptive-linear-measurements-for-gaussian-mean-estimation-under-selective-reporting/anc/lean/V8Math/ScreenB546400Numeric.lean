import V8Math.ScreenB546400Data00000
import V8Math.ScreenB546400Data01024
import V8Math.ScreenB546400Data02048
import V8Math.ScreenB546400Data03072
import V8Math.ScreenB546400Data04096
import V8Math.ScreenB546400Data05120
import V8Math.ScreenB546400Data06144
import V8Math.ScreenB546400Data07168
import V8Math.ScreenB546400Data08192
import V8Math.ScreenB546400Data09216
import V8Math.ScreenB546400Data10240
import V8Math.ScreenB546400Data11264
import V8Math.ScreenB546400Data12288
import V8Math.ScreenB546400Data13312
import V8Math.ScreenB546400Data14336
import V8Math.ScreenB546400Data15360

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB546400Rows00000_02048 : List CellEndpoint := screenB546400Rows00000_01024++screenB546400Rows01024_02048
theorem screenB546400Block00000_02048 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00000 screenB546400Boundary02048 screenB546400Rows00000_02048 :=
  screenB546400Block00000_01024.append screenB546400Block01024_02048

def screenB546400Rows02048_04096 : List CellEndpoint := screenB546400Rows02048_03072++screenB546400Rows03072_04096
theorem screenB546400Block02048_04096 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02048 screenB546400Boundary04096 screenB546400Rows02048_04096 :=
  screenB546400Block02048_03072.append screenB546400Block03072_04096

def screenB546400Rows00000_04096 : List CellEndpoint := screenB546400Rows00000_02048++screenB546400Rows02048_04096
theorem screenB546400Block00000_04096 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00000 screenB546400Boundary04096 screenB546400Rows00000_04096 :=
  screenB546400Block00000_02048.append screenB546400Block02048_04096

def screenB546400Rows04096_06144 : List CellEndpoint := screenB546400Rows04096_05120++screenB546400Rows05120_06144
theorem screenB546400Block04096_06144 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04096 screenB546400Boundary06144 screenB546400Rows04096_06144 :=
  screenB546400Block04096_05120.append screenB546400Block05120_06144

def screenB546400Rows06144_08192 : List CellEndpoint := screenB546400Rows06144_07168++screenB546400Rows07168_08192
theorem screenB546400Block06144_08192 : GridCertificateBlock screenB546400Parameters screenB546400Boundary06144 screenB546400Boundary08192 screenB546400Rows06144_08192 :=
  screenB546400Block06144_07168.append screenB546400Block07168_08192

def screenB546400Rows04096_08192 : List CellEndpoint := screenB546400Rows04096_06144++screenB546400Rows06144_08192
theorem screenB546400Block04096_08192 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04096 screenB546400Boundary08192 screenB546400Rows04096_08192 :=
  screenB546400Block04096_06144.append screenB546400Block06144_08192

def screenB546400Rows00000_08192 : List CellEndpoint := screenB546400Rows00000_04096++screenB546400Rows04096_08192
theorem screenB546400Block00000_08192 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00000 screenB546400Boundary08192 screenB546400Rows00000_08192 :=
  screenB546400Block00000_04096.append screenB546400Block04096_08192

def screenB546400Rows08192_10240 : List CellEndpoint := screenB546400Rows08192_09216++screenB546400Rows09216_10240
theorem screenB546400Block08192_10240 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08192 screenB546400Boundary10240 screenB546400Rows08192_10240 :=
  screenB546400Block08192_09216.append screenB546400Block09216_10240

def screenB546400Rows10240_12288 : List CellEndpoint := screenB546400Rows10240_11264++screenB546400Rows11264_12288
theorem screenB546400Block10240_12288 : GridCertificateBlock screenB546400Parameters screenB546400Boundary10240 screenB546400Boundary12288 screenB546400Rows10240_12288 :=
  screenB546400Block10240_11264.append screenB546400Block11264_12288

def screenB546400Rows08192_12288 : List CellEndpoint := screenB546400Rows08192_10240++screenB546400Rows10240_12288
theorem screenB546400Block08192_12288 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08192 screenB546400Boundary12288 screenB546400Rows08192_12288 :=
  screenB546400Block08192_10240.append screenB546400Block10240_12288

def screenB546400Rows12288_14336 : List CellEndpoint := screenB546400Rows12288_13312++screenB546400Rows13312_14336
theorem screenB546400Block12288_14336 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12288 screenB546400Boundary14336 screenB546400Rows12288_14336 :=
  screenB546400Block12288_13312.append screenB546400Block13312_14336

def screenB546400Rows14336_16384 : List CellEndpoint := screenB546400Rows14336_15360++screenB546400Rows15360_16384
theorem screenB546400Block14336_16384 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14336 screenB546400Boundary16384 screenB546400Rows14336_16384 :=
  screenB546400Block14336_15360.append screenB546400Block15360_16384

def screenB546400Rows12288_16384 : List CellEndpoint := screenB546400Rows12288_14336++screenB546400Rows14336_16384
theorem screenB546400Block12288_16384 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12288 screenB546400Boundary16384 screenB546400Rows12288_16384 :=
  screenB546400Block12288_14336.append screenB546400Block14336_16384

def screenB546400Rows08192_16384 : List CellEndpoint := screenB546400Rows08192_12288++screenB546400Rows12288_16384
theorem screenB546400Block08192_16384 : GridCertificateBlock screenB546400Parameters screenB546400Boundary08192 screenB546400Boundary16384 screenB546400Rows08192_16384 :=
  screenB546400Block08192_12288.append screenB546400Block12288_16384

def screenB546400Rows00000_16384 : List CellEndpoint := screenB546400Rows00000_08192++screenB546400Rows08192_16384
theorem screenB546400Block00000_16384 : GridCertificateBlock screenB546400Parameters screenB546400Boundary00000 screenB546400Boundary16384 screenB546400Rows00000_16384 :=
  screenB546400Block00000_08192.append screenB546400Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenB546400Length : screenB546400Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenB546400Block00000_16384 rfl rfl
theorem screenB546400Cells : checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 0 screenB546400Rows00000_16384 = true :=
  screenB546400Block00000_16384.quantiles
theorem screenB546400Meta : checkEndpointMeta 3161332465331600000 ⟨8000000,8000000⟩ 0 screenB546400Rows00000_16384 = true :=
  screenB546400Block00000_16384.metadata
theorem screenB546400Moments : screenB546400Parameters.cutBounds.Block 447000 28
    (fastRoundedRows 447000 28 0 screenB546400Rows00000_16384) MomentAccumulator.empty
    screenB546400Boundary00000.lowSuffix screenB546400Boundary16384.highPrefix MomentAccumulator.empty :=
  screenB546400Block00000_16384.moments

end V8.RealModel.ScreenGrid
