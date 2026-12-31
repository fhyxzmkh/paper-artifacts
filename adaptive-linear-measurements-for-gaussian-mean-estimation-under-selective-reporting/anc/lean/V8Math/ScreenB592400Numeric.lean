import V8Math.ScreenB592400Data00000
import V8Math.ScreenB592400Data01024
import V8Math.ScreenB592400Data02048
import V8Math.ScreenB592400Data03072
import V8Math.ScreenB592400Data04096
import V8Math.ScreenB592400Data05120
import V8Math.ScreenB592400Data06144
import V8Math.ScreenB592400Data07168
import V8Math.ScreenB592400Data08192
import V8Math.ScreenB592400Data09216
import V8Math.ScreenB592400Data10240
import V8Math.ScreenB592400Data11264
import V8Math.ScreenB592400Data12288
import V8Math.ScreenB592400Data13312
import V8Math.ScreenB592400Data14336
import V8Math.ScreenB592400Data15360

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB592400Rows00000_02048 : List CellEndpoint := screenB592400Rows00000_01024++screenB592400Rows01024_02048
theorem screenB592400Block00000_02048 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00000 screenB592400Boundary02048 screenB592400Rows00000_02048 :=
  screenB592400Block00000_01024.append screenB592400Block01024_02048

def screenB592400Rows02048_04096 : List CellEndpoint := screenB592400Rows02048_03072++screenB592400Rows03072_04096
theorem screenB592400Block02048_04096 : GridCertificateBlock screenB592400Parameters screenB592400Boundary02048 screenB592400Boundary04096 screenB592400Rows02048_04096 :=
  screenB592400Block02048_03072.append screenB592400Block03072_04096

def screenB592400Rows00000_04096 : List CellEndpoint := screenB592400Rows00000_02048++screenB592400Rows02048_04096
theorem screenB592400Block00000_04096 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00000 screenB592400Boundary04096 screenB592400Rows00000_04096 :=
  screenB592400Block00000_02048.append screenB592400Block02048_04096

def screenB592400Rows04096_06144 : List CellEndpoint := screenB592400Rows04096_05120++screenB592400Rows05120_06144
theorem screenB592400Block04096_06144 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04096 screenB592400Boundary06144 screenB592400Rows04096_06144 :=
  screenB592400Block04096_05120.append screenB592400Block05120_06144

def screenB592400Rows06144_08192 : List CellEndpoint := screenB592400Rows06144_07168++screenB592400Rows07168_08192
theorem screenB592400Block06144_08192 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06144 screenB592400Boundary08192 screenB592400Rows06144_08192 :=
  screenB592400Block06144_07168.append screenB592400Block07168_08192

def screenB592400Rows04096_08192 : List CellEndpoint := screenB592400Rows04096_06144++screenB592400Rows06144_08192
theorem screenB592400Block04096_08192 : GridCertificateBlock screenB592400Parameters screenB592400Boundary04096 screenB592400Boundary08192 screenB592400Rows04096_08192 :=
  screenB592400Block04096_06144.append screenB592400Block06144_08192

def screenB592400Rows00000_08192 : List CellEndpoint := screenB592400Rows00000_04096++screenB592400Rows04096_08192
theorem screenB592400Block00000_08192 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00000 screenB592400Boundary08192 screenB592400Rows00000_08192 :=
  screenB592400Block00000_04096.append screenB592400Block04096_08192

def screenB592400Rows08192_10240 : List CellEndpoint := screenB592400Rows08192_09216++screenB592400Rows09216_10240
theorem screenB592400Block08192_10240 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08192 screenB592400Boundary10240 screenB592400Rows08192_10240 :=
  screenB592400Block08192_09216.append screenB592400Block09216_10240

def screenB592400Rows10240_12288 : List CellEndpoint := screenB592400Rows10240_11264++screenB592400Rows11264_12288
theorem screenB592400Block10240_12288 : GridCertificateBlock screenB592400Parameters screenB592400Boundary10240 screenB592400Boundary12288 screenB592400Rows10240_12288 :=
  screenB592400Block10240_11264.append screenB592400Block11264_12288

def screenB592400Rows08192_12288 : List CellEndpoint := screenB592400Rows08192_10240++screenB592400Rows10240_12288
theorem screenB592400Block08192_12288 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08192 screenB592400Boundary12288 screenB592400Rows08192_12288 :=
  screenB592400Block08192_10240.append screenB592400Block10240_12288

def screenB592400Rows12288_14336 : List CellEndpoint := screenB592400Rows12288_13312++screenB592400Rows13312_14336
theorem screenB592400Block12288_14336 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12288 screenB592400Boundary14336 screenB592400Rows12288_14336 :=
  screenB592400Block12288_13312.append screenB592400Block13312_14336

def screenB592400Rows14336_16384 : List CellEndpoint := screenB592400Rows14336_15360++screenB592400Rows15360_16384
theorem screenB592400Block14336_16384 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14336 screenB592400Boundary16384 screenB592400Rows14336_16384 :=
  screenB592400Block14336_15360.append screenB592400Block15360_16384

def screenB592400Rows12288_16384 : List CellEndpoint := screenB592400Rows12288_14336++screenB592400Rows14336_16384
theorem screenB592400Block12288_16384 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12288 screenB592400Boundary16384 screenB592400Rows12288_16384 :=
  screenB592400Block12288_14336.append screenB592400Block14336_16384

def screenB592400Rows08192_16384 : List CellEndpoint := screenB592400Rows08192_12288++screenB592400Rows12288_16384
theorem screenB592400Block08192_16384 : GridCertificateBlock screenB592400Parameters screenB592400Boundary08192 screenB592400Boundary16384 screenB592400Rows08192_16384 :=
  screenB592400Block08192_12288.append screenB592400Block12288_16384

def screenB592400Rows00000_16384 : List CellEndpoint := screenB592400Rows00000_08192++screenB592400Rows08192_16384
theorem screenB592400Block00000_16384 : GridCertificateBlock screenB592400Parameters screenB592400Boundary00000 screenB592400Boundary16384 screenB592400Rows00000_16384 :=
  screenB592400Block00000_08192.append screenB592400Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenB592400Length : screenB592400Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenB592400Block00000_16384 rfl rfl
theorem screenB592400Cells : checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 0 screenB592400Rows00000_16384 = true :=
  screenB592400Block00000_16384.quantiles
theorem screenB592400Meta : checkEndpointMeta 3132429099631720000 ⟨8000000,8000000⟩ 0 screenB592400Rows00000_16384 = true :=
  screenB592400Block00000_16384.metadata
theorem screenB592400Moments : screenB592400Parameters.cutBounds.Block 485000 28
    (fastRoundedRows 485000 28 0 screenB592400Rows00000_16384) MomentAccumulator.empty
    screenB592400Boundary00000.lowSuffix screenB592400Boundary16384.highPrefix MomentAccumulator.empty :=
  screenB592400Block00000_16384.moments

end V8.RealModel.ScreenGrid
