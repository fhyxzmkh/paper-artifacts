import V8Math.ScreenB541500Data00000
import V8Math.ScreenB541500Data01024
import V8Math.ScreenB541500Data02048
import V8Math.ScreenB541500Data03072
import V8Math.ScreenB541500Data04096
import V8Math.ScreenB541500Data05120
import V8Math.ScreenB541500Data06144
import V8Math.ScreenB541500Data07168
import V8Math.ScreenB541500Data08192
import V8Math.ScreenB541500Data09216
import V8Math.ScreenB541500Data10240
import V8Math.ScreenB541500Data11264
import V8Math.ScreenB541500Data12288
import V8Math.ScreenB541500Data13312
import V8Math.ScreenB541500Data14336
import V8Math.ScreenB541500Data15360

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB541500Rows00000_02048 : List CellEndpoint := screenB541500Rows00000_01024++screenB541500Rows01024_02048
theorem screenB541500Block00000_02048 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00000 screenB541500Boundary02048 screenB541500Rows00000_02048 :=
  screenB541500Block00000_01024.append screenB541500Block01024_02048

def screenB541500Rows02048_04096 : List CellEndpoint := screenB541500Rows02048_03072++screenB541500Rows03072_04096
theorem screenB541500Block02048_04096 : GridCertificateBlock screenB541500Parameters screenB541500Boundary02048 screenB541500Boundary04096 screenB541500Rows02048_04096 :=
  screenB541500Block02048_03072.append screenB541500Block03072_04096

def screenB541500Rows00000_04096 : List CellEndpoint := screenB541500Rows00000_02048++screenB541500Rows02048_04096
theorem screenB541500Block00000_04096 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00000 screenB541500Boundary04096 screenB541500Rows00000_04096 :=
  screenB541500Block00000_02048.append screenB541500Block02048_04096

def screenB541500Rows04096_06144 : List CellEndpoint := screenB541500Rows04096_05120++screenB541500Rows05120_06144
theorem screenB541500Block04096_06144 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04096 screenB541500Boundary06144 screenB541500Rows04096_06144 :=
  screenB541500Block04096_05120.append screenB541500Block05120_06144

def screenB541500Rows06144_08192 : List CellEndpoint := screenB541500Rows06144_07168++screenB541500Rows07168_08192
theorem screenB541500Block06144_08192 : GridCertificateBlock screenB541500Parameters screenB541500Boundary06144 screenB541500Boundary08192 screenB541500Rows06144_08192 :=
  screenB541500Block06144_07168.append screenB541500Block07168_08192

def screenB541500Rows04096_08192 : List CellEndpoint := screenB541500Rows04096_06144++screenB541500Rows06144_08192
theorem screenB541500Block04096_08192 : GridCertificateBlock screenB541500Parameters screenB541500Boundary04096 screenB541500Boundary08192 screenB541500Rows04096_08192 :=
  screenB541500Block04096_06144.append screenB541500Block06144_08192

def screenB541500Rows00000_08192 : List CellEndpoint := screenB541500Rows00000_04096++screenB541500Rows04096_08192
theorem screenB541500Block00000_08192 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00000 screenB541500Boundary08192 screenB541500Rows00000_08192 :=
  screenB541500Block00000_04096.append screenB541500Block04096_08192

def screenB541500Rows08192_10240 : List CellEndpoint := screenB541500Rows08192_09216++screenB541500Rows09216_10240
theorem screenB541500Block08192_10240 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08192 screenB541500Boundary10240 screenB541500Rows08192_10240 :=
  screenB541500Block08192_09216.append screenB541500Block09216_10240

def screenB541500Rows10240_12288 : List CellEndpoint := screenB541500Rows10240_11264++screenB541500Rows11264_12288
theorem screenB541500Block10240_12288 : GridCertificateBlock screenB541500Parameters screenB541500Boundary10240 screenB541500Boundary12288 screenB541500Rows10240_12288 :=
  screenB541500Block10240_11264.append screenB541500Block11264_12288

def screenB541500Rows08192_12288 : List CellEndpoint := screenB541500Rows08192_10240++screenB541500Rows10240_12288
theorem screenB541500Block08192_12288 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08192 screenB541500Boundary12288 screenB541500Rows08192_12288 :=
  screenB541500Block08192_10240.append screenB541500Block10240_12288

def screenB541500Rows12288_14336 : List CellEndpoint := screenB541500Rows12288_13312++screenB541500Rows13312_14336
theorem screenB541500Block12288_14336 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12288 screenB541500Boundary14336 screenB541500Rows12288_14336 :=
  screenB541500Block12288_13312.append screenB541500Block13312_14336

def screenB541500Rows14336_16384 : List CellEndpoint := screenB541500Rows14336_15360++screenB541500Rows15360_16384
theorem screenB541500Block14336_16384 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14336 screenB541500Boundary16384 screenB541500Rows14336_16384 :=
  screenB541500Block14336_15360.append screenB541500Block15360_16384

def screenB541500Rows12288_16384 : List CellEndpoint := screenB541500Rows12288_14336++screenB541500Rows14336_16384
theorem screenB541500Block12288_16384 : GridCertificateBlock screenB541500Parameters screenB541500Boundary12288 screenB541500Boundary16384 screenB541500Rows12288_16384 :=
  screenB541500Block12288_14336.append screenB541500Block14336_16384

def screenB541500Rows08192_16384 : List CellEndpoint := screenB541500Rows08192_12288++screenB541500Rows12288_16384
theorem screenB541500Block08192_16384 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08192 screenB541500Boundary16384 screenB541500Rows08192_16384 :=
  screenB541500Block08192_12288.append screenB541500Block12288_16384

def screenB541500Rows00000_16384 : List CellEndpoint := screenB541500Rows00000_08192++screenB541500Rows08192_16384
theorem screenB541500Block00000_16384 : GridCertificateBlock screenB541500Parameters screenB541500Boundary00000 screenB541500Boundary16384 screenB541500Rows00000_16384 :=
  screenB541500Block00000_08192.append screenB541500Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenB541500Length : screenB541500Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenB541500Block00000_16384 rfl rfl
theorem screenB541500Cells : checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 0 screenB541500Rows00000_16384 = true :=
  screenB541500Block00000_16384.quantiles
theorem screenB541500Meta : checkEndpointMeta 3164596441250160000 ⟨8000000,8000000⟩ 0 screenB541500Rows00000_16384 = true :=
  screenB541500Block00000_16384.metadata
theorem screenB541500Moments : screenB541500Parameters.cutBounds.Block 443000 28
    (fastRoundedRows 443000 28 0 screenB541500Rows00000_16384) MomentAccumulator.empty
    screenB541500Boundary00000.lowSuffix screenB541500Boundary16384.highPrefix MomentAccumulator.empty :=
  screenB541500Block00000_16384.moments

end V8.RealModel.ScreenGrid
