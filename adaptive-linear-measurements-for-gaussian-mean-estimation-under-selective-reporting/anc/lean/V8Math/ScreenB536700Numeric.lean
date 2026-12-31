import V8Math.ScreenB536700Data00000
import V8Math.ScreenB536700Data01024
import V8Math.ScreenB536700Data02048
import V8Math.ScreenB536700Data03072
import V8Math.ScreenB536700Data04096
import V8Math.ScreenB536700Data05120
import V8Math.ScreenB536700Data06144
import V8Math.ScreenB536700Data07168
import V8Math.ScreenB536700Data08192
import V8Math.ScreenB536700Data09216
import V8Math.ScreenB536700Data10240
import V8Math.ScreenB536700Data11264
import V8Math.ScreenB536700Data12288
import V8Math.ScreenB536700Data13312
import V8Math.ScreenB536700Data14336
import V8Math.ScreenB536700Data15360

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB536700Rows00000_02048 : List CellEndpoint := screenB536700Rows00000_01024++screenB536700Rows01024_02048
theorem screenB536700Block00000_02048 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00000 screenB536700Boundary02048 screenB536700Rows00000_02048 :=
  screenB536700Block00000_01024.append screenB536700Block01024_02048

def screenB536700Rows02048_04096 : List CellEndpoint := screenB536700Rows02048_03072++screenB536700Rows03072_04096
theorem screenB536700Block02048_04096 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02048 screenB536700Boundary04096 screenB536700Rows02048_04096 :=
  screenB536700Block02048_03072.append screenB536700Block03072_04096

def screenB536700Rows00000_04096 : List CellEndpoint := screenB536700Rows00000_02048++screenB536700Rows02048_04096
theorem screenB536700Block00000_04096 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00000 screenB536700Boundary04096 screenB536700Rows00000_04096 :=
  screenB536700Block00000_02048.append screenB536700Block02048_04096

def screenB536700Rows04096_06144 : List CellEndpoint := screenB536700Rows04096_05120++screenB536700Rows05120_06144
theorem screenB536700Block04096_06144 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04096 screenB536700Boundary06144 screenB536700Rows04096_06144 :=
  screenB536700Block04096_05120.append screenB536700Block05120_06144

def screenB536700Rows06144_08192 : List CellEndpoint := screenB536700Rows06144_07168++screenB536700Rows07168_08192
theorem screenB536700Block06144_08192 : GridCertificateBlock screenB536700Parameters screenB536700Boundary06144 screenB536700Boundary08192 screenB536700Rows06144_08192 :=
  screenB536700Block06144_07168.append screenB536700Block07168_08192

def screenB536700Rows04096_08192 : List CellEndpoint := screenB536700Rows04096_06144++screenB536700Rows06144_08192
theorem screenB536700Block04096_08192 : GridCertificateBlock screenB536700Parameters screenB536700Boundary04096 screenB536700Boundary08192 screenB536700Rows04096_08192 :=
  screenB536700Block04096_06144.append screenB536700Block06144_08192

def screenB536700Rows00000_08192 : List CellEndpoint := screenB536700Rows00000_04096++screenB536700Rows04096_08192
theorem screenB536700Block00000_08192 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00000 screenB536700Boundary08192 screenB536700Rows00000_08192 :=
  screenB536700Block00000_04096.append screenB536700Block04096_08192

def screenB536700Rows08192_10240 : List CellEndpoint := screenB536700Rows08192_09216++screenB536700Rows09216_10240
theorem screenB536700Block08192_10240 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08192 screenB536700Boundary10240 screenB536700Rows08192_10240 :=
  screenB536700Block08192_09216.append screenB536700Block09216_10240

def screenB536700Rows10240_12288 : List CellEndpoint := screenB536700Rows10240_11264++screenB536700Rows11264_12288
theorem screenB536700Block10240_12288 : GridCertificateBlock screenB536700Parameters screenB536700Boundary10240 screenB536700Boundary12288 screenB536700Rows10240_12288 :=
  screenB536700Block10240_11264.append screenB536700Block11264_12288

def screenB536700Rows08192_12288 : List CellEndpoint := screenB536700Rows08192_10240++screenB536700Rows10240_12288
theorem screenB536700Block08192_12288 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08192 screenB536700Boundary12288 screenB536700Rows08192_12288 :=
  screenB536700Block08192_10240.append screenB536700Block10240_12288

def screenB536700Rows12288_14336 : List CellEndpoint := screenB536700Rows12288_13312++screenB536700Rows13312_14336
theorem screenB536700Block12288_14336 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12288 screenB536700Boundary14336 screenB536700Rows12288_14336 :=
  screenB536700Block12288_13312.append screenB536700Block13312_14336

def screenB536700Rows14336_16384 : List CellEndpoint := screenB536700Rows14336_15360++screenB536700Rows15360_16384
theorem screenB536700Block14336_16384 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14336 screenB536700Boundary16384 screenB536700Rows14336_16384 :=
  screenB536700Block14336_15360.append screenB536700Block15360_16384

def screenB536700Rows12288_16384 : List CellEndpoint := screenB536700Rows12288_14336++screenB536700Rows14336_16384
theorem screenB536700Block12288_16384 : GridCertificateBlock screenB536700Parameters screenB536700Boundary12288 screenB536700Boundary16384 screenB536700Rows12288_16384 :=
  screenB536700Block12288_14336.append screenB536700Block14336_16384

def screenB536700Rows08192_16384 : List CellEndpoint := screenB536700Rows08192_12288++screenB536700Rows12288_16384
theorem screenB536700Block08192_16384 : GridCertificateBlock screenB536700Parameters screenB536700Boundary08192 screenB536700Boundary16384 screenB536700Rows08192_16384 :=
  screenB536700Block08192_12288.append screenB536700Block12288_16384

def screenB536700Rows00000_16384 : List CellEndpoint := screenB536700Rows00000_08192++screenB536700Rows08192_16384
theorem screenB536700Block00000_16384 : GridCertificateBlock screenB536700Parameters screenB536700Boundary00000 screenB536700Boundary16384 screenB536700Rows00000_16384 :=
  screenB536700Block00000_08192.append screenB536700Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenB536700Length : screenB536700Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenB536700Block00000_16384 rfl rfl
theorem screenB536700Cells : checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 0 screenB536700Rows00000_16384 = true :=
  screenB536700Block00000_16384.quantiles
theorem screenB536700Meta : checkEndpointMeta 3167903364220280000 ⟨8000000,8000000⟩ 0 screenB536700Rows00000_16384 = true :=
  screenB536700Block00000_16384.metadata
theorem screenB536700Moments : screenB536700Parameters.cutBounds.Block 439000 28
    (fastRoundedRows 439000 28 0 screenB536700Rows00000_16384) MomentAccumulator.empty
    screenB536700Boundary00000.lowSuffix screenB536700Boundary16384.highPrefix MomentAccumulator.empty :=
  screenB536700Block00000_16384.moments

end V8.RealModel.ScreenGrid
