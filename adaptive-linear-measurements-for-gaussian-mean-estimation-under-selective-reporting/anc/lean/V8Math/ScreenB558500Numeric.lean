import V8Math.ScreenB558500Data00000
import V8Math.ScreenB558500Data01024
import V8Math.ScreenB558500Data02048
import V8Math.ScreenB558500Data03072
import V8Math.ScreenB558500Data04096
import V8Math.ScreenB558500Data05120
import V8Math.ScreenB558500Data06144
import V8Math.ScreenB558500Data07168
import V8Math.ScreenB558500Data08192
import V8Math.ScreenB558500Data09216
import V8Math.ScreenB558500Data10240
import V8Math.ScreenB558500Data11264
import V8Math.ScreenB558500Data12288
import V8Math.ScreenB558500Data13312
import V8Math.ScreenB558500Data14336
import V8Math.ScreenB558500Data15360

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB558500Rows00000_02048 : List CellEndpoint := screenB558500Rows00000_01024++screenB558500Rows01024_02048
theorem screenB558500Block00000_02048 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00000 screenB558500Boundary02048 screenB558500Rows00000_02048 :=
  screenB558500Block00000_01024.append screenB558500Block01024_02048

def screenB558500Rows02048_04096 : List CellEndpoint := screenB558500Rows02048_03072++screenB558500Rows03072_04096
theorem screenB558500Block02048_04096 : GridCertificateBlock screenB558500Parameters screenB558500Boundary02048 screenB558500Boundary04096 screenB558500Rows02048_04096 :=
  screenB558500Block02048_03072.append screenB558500Block03072_04096

def screenB558500Rows00000_04096 : List CellEndpoint := screenB558500Rows00000_02048++screenB558500Rows02048_04096
theorem screenB558500Block00000_04096 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00000 screenB558500Boundary04096 screenB558500Rows00000_04096 :=
  screenB558500Block00000_02048.append screenB558500Block02048_04096

def screenB558500Rows04096_06144 : List CellEndpoint := screenB558500Rows04096_05120++screenB558500Rows05120_06144
theorem screenB558500Block04096_06144 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04096 screenB558500Boundary06144 screenB558500Rows04096_06144 :=
  screenB558500Block04096_05120.append screenB558500Block05120_06144

def screenB558500Rows06144_08192 : List CellEndpoint := screenB558500Rows06144_07168++screenB558500Rows07168_08192
theorem screenB558500Block06144_08192 : GridCertificateBlock screenB558500Parameters screenB558500Boundary06144 screenB558500Boundary08192 screenB558500Rows06144_08192 :=
  screenB558500Block06144_07168.append screenB558500Block07168_08192

def screenB558500Rows04096_08192 : List CellEndpoint := screenB558500Rows04096_06144++screenB558500Rows06144_08192
theorem screenB558500Block04096_08192 : GridCertificateBlock screenB558500Parameters screenB558500Boundary04096 screenB558500Boundary08192 screenB558500Rows04096_08192 :=
  screenB558500Block04096_06144.append screenB558500Block06144_08192

def screenB558500Rows00000_08192 : List CellEndpoint := screenB558500Rows00000_04096++screenB558500Rows04096_08192
theorem screenB558500Block00000_08192 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00000 screenB558500Boundary08192 screenB558500Rows00000_08192 :=
  screenB558500Block00000_04096.append screenB558500Block04096_08192

def screenB558500Rows08192_10240 : List CellEndpoint := screenB558500Rows08192_09216++screenB558500Rows09216_10240
theorem screenB558500Block08192_10240 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08192 screenB558500Boundary10240 screenB558500Rows08192_10240 :=
  screenB558500Block08192_09216.append screenB558500Block09216_10240

def screenB558500Rows10240_12288 : List CellEndpoint := screenB558500Rows10240_11264++screenB558500Rows11264_12288
theorem screenB558500Block10240_12288 : GridCertificateBlock screenB558500Parameters screenB558500Boundary10240 screenB558500Boundary12288 screenB558500Rows10240_12288 :=
  screenB558500Block10240_11264.append screenB558500Block11264_12288

def screenB558500Rows08192_12288 : List CellEndpoint := screenB558500Rows08192_10240++screenB558500Rows10240_12288
theorem screenB558500Block08192_12288 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08192 screenB558500Boundary12288 screenB558500Rows08192_12288 :=
  screenB558500Block08192_10240.append screenB558500Block10240_12288

def screenB558500Rows12288_14336 : List CellEndpoint := screenB558500Rows12288_13312++screenB558500Rows13312_14336
theorem screenB558500Block12288_14336 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12288 screenB558500Boundary14336 screenB558500Rows12288_14336 :=
  screenB558500Block12288_13312.append screenB558500Block13312_14336

def screenB558500Rows14336_16384 : List CellEndpoint := screenB558500Rows14336_15360++screenB558500Rows15360_16384
theorem screenB558500Block14336_16384 : GridCertificateBlock screenB558500Parameters screenB558500Boundary14336 screenB558500Boundary16384 screenB558500Rows14336_16384 :=
  screenB558500Block14336_15360.append screenB558500Block15360_16384

def screenB558500Rows12288_16384 : List CellEndpoint := screenB558500Rows12288_14336++screenB558500Rows14336_16384
theorem screenB558500Block12288_16384 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12288 screenB558500Boundary16384 screenB558500Rows12288_16384 :=
  screenB558500Block12288_14336.append screenB558500Block14336_16384

def screenB558500Rows08192_16384 : List CellEndpoint := screenB558500Rows08192_12288++screenB558500Rows12288_16384
theorem screenB558500Block08192_16384 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08192 screenB558500Boundary16384 screenB558500Rows08192_16384 :=
  screenB558500Block08192_12288.append screenB558500Block12288_16384

def screenB558500Rows00000_16384 : List CellEndpoint := screenB558500Rows00000_08192++screenB558500Rows08192_16384
theorem screenB558500Block00000_16384 : GridCertificateBlock screenB558500Parameters screenB558500Boundary00000 screenB558500Boundary16384 screenB558500Rows00000_16384 :=
  screenB558500Block00000_08192.append screenB558500Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenB558500Length : screenB558500Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenB558500Block00000_16384 rfl rfl
theorem screenB558500Cells : checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 0 screenB558500Rows00000_16384 = true :=
  screenB558500Block00000_16384.quantiles
theorem screenB558500Meta : checkEndpointMeta 3153365787267220000 ⟨8000000,8000000⟩ 0 screenB558500Rows00000_16384 = true :=
  screenB558500Block00000_16384.metadata
theorem screenB558500Moments : screenB558500Parameters.cutBounds.Block 457000 28
    (fastRoundedRows 457000 28 0 screenB558500Rows00000_16384) MomentAccumulator.empty
    screenB558500Boundary00000.lowSuffix screenB558500Boundary16384.highPrefix MomentAccumulator.empty :=
  screenB558500Block00000_16384.moments

end V8.RealModel.ScreenGrid
