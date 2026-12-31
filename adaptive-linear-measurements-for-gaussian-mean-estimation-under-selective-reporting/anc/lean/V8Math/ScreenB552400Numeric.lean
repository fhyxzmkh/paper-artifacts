import V8Math.ScreenB552400Data00000
import V8Math.ScreenB552400Data01024
import V8Math.ScreenB552400Data02048
import V8Math.ScreenB552400Data03072
import V8Math.ScreenB552400Data04096
import V8Math.ScreenB552400Data05120
import V8Math.ScreenB552400Data06144
import V8Math.ScreenB552400Data07168
import V8Math.ScreenB552400Data08192
import V8Math.ScreenB552400Data09216
import V8Math.ScreenB552400Data10240
import V8Math.ScreenB552400Data11264
import V8Math.ScreenB552400Data12288
import V8Math.ScreenB552400Data13312
import V8Math.ScreenB552400Data14336
import V8Math.ScreenB552400Data15360

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB552400Rows00000_02048 : List CellEndpoint := screenB552400Rows00000_01024++screenB552400Rows01024_02048
theorem screenB552400Block00000_02048 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00000 screenB552400Boundary02048 screenB552400Rows00000_02048 :=
  screenB552400Block00000_01024.append screenB552400Block01024_02048

def screenB552400Rows02048_04096 : List CellEndpoint := screenB552400Rows02048_03072++screenB552400Rows03072_04096
theorem screenB552400Block02048_04096 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02048 screenB552400Boundary04096 screenB552400Rows02048_04096 :=
  screenB552400Block02048_03072.append screenB552400Block03072_04096

def screenB552400Rows00000_04096 : List CellEndpoint := screenB552400Rows00000_02048++screenB552400Rows02048_04096
theorem screenB552400Block00000_04096 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00000 screenB552400Boundary04096 screenB552400Rows00000_04096 :=
  screenB552400Block00000_02048.append screenB552400Block02048_04096

def screenB552400Rows04096_06144 : List CellEndpoint := screenB552400Rows04096_05120++screenB552400Rows05120_06144
theorem screenB552400Block04096_06144 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04096 screenB552400Boundary06144 screenB552400Rows04096_06144 :=
  screenB552400Block04096_05120.append screenB552400Block05120_06144

def screenB552400Rows06144_08192 : List CellEndpoint := screenB552400Rows06144_07168++screenB552400Rows07168_08192
theorem screenB552400Block06144_08192 : GridCertificateBlock screenB552400Parameters screenB552400Boundary06144 screenB552400Boundary08192 screenB552400Rows06144_08192 :=
  screenB552400Block06144_07168.append screenB552400Block07168_08192

def screenB552400Rows04096_08192 : List CellEndpoint := screenB552400Rows04096_06144++screenB552400Rows06144_08192
theorem screenB552400Block04096_08192 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04096 screenB552400Boundary08192 screenB552400Rows04096_08192 :=
  screenB552400Block04096_06144.append screenB552400Block06144_08192

def screenB552400Rows00000_08192 : List CellEndpoint := screenB552400Rows00000_04096++screenB552400Rows04096_08192
theorem screenB552400Block00000_08192 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00000 screenB552400Boundary08192 screenB552400Rows00000_08192 :=
  screenB552400Block00000_04096.append screenB552400Block04096_08192

def screenB552400Rows08192_10240 : List CellEndpoint := screenB552400Rows08192_09216++screenB552400Rows09216_10240
theorem screenB552400Block08192_10240 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08192 screenB552400Boundary10240 screenB552400Rows08192_10240 :=
  screenB552400Block08192_09216.append screenB552400Block09216_10240

def screenB552400Rows10240_12288 : List CellEndpoint := screenB552400Rows10240_11264++screenB552400Rows11264_12288
theorem screenB552400Block10240_12288 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10240 screenB552400Boundary12288 screenB552400Rows10240_12288 :=
  screenB552400Block10240_11264.append screenB552400Block11264_12288

def screenB552400Rows08192_12288 : List CellEndpoint := screenB552400Rows08192_10240++screenB552400Rows10240_12288
theorem screenB552400Block08192_12288 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08192 screenB552400Boundary12288 screenB552400Rows08192_12288 :=
  screenB552400Block08192_10240.append screenB552400Block10240_12288

def screenB552400Rows12288_14336 : List CellEndpoint := screenB552400Rows12288_13312++screenB552400Rows13312_14336
theorem screenB552400Block12288_14336 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12288 screenB552400Boundary14336 screenB552400Rows12288_14336 :=
  screenB552400Block12288_13312.append screenB552400Block13312_14336

def screenB552400Rows14336_16384 : List CellEndpoint := screenB552400Rows14336_15360++screenB552400Rows15360_16384
theorem screenB552400Block14336_16384 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14336 screenB552400Boundary16384 screenB552400Rows14336_16384 :=
  screenB552400Block14336_15360.append screenB552400Block15360_16384

def screenB552400Rows12288_16384 : List CellEndpoint := screenB552400Rows12288_14336++screenB552400Rows14336_16384
theorem screenB552400Block12288_16384 : GridCertificateBlock screenB552400Parameters screenB552400Boundary12288 screenB552400Boundary16384 screenB552400Rows12288_16384 :=
  screenB552400Block12288_14336.append screenB552400Block14336_16384

def screenB552400Rows08192_16384 : List CellEndpoint := screenB552400Rows08192_12288++screenB552400Rows12288_16384
theorem screenB552400Block08192_16384 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08192 screenB552400Boundary16384 screenB552400Rows08192_16384 :=
  screenB552400Block08192_12288.append screenB552400Block12288_16384

def screenB552400Rows00000_16384 : List CellEndpoint := screenB552400Rows00000_08192++screenB552400Rows08192_16384
theorem screenB552400Block00000_16384 : GridCertificateBlock screenB552400Parameters screenB552400Boundary00000 screenB552400Boundary16384 screenB552400Rows00000_16384 :=
  screenB552400Block00000_08192.append screenB552400Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenB552400Length : screenB552400Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenB552400Block00000_16384 rfl rfl
theorem screenB552400Cells : checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 0 screenB552400Rows00000_16384 = true :=
  screenB552400Block00000_16384.quantiles
theorem screenB552400Meta : checkEndpointMeta 3157316916010740000 ⟨8000000,8000000⟩ 0 screenB552400Rows00000_16384 = true :=
  screenB552400Block00000_16384.metadata
theorem screenB552400Moments : screenB552400Parameters.cutBounds.Block 452000 28
    (fastRoundedRows 452000 28 0 screenB552400Rows00000_16384) MomentAccumulator.empty
    screenB552400Boundary00000.lowSuffix screenB552400Boundary16384.highPrefix MomentAccumulator.empty :=
  screenB552400Block00000_16384.moments

end V8.RealModel.ScreenGrid
