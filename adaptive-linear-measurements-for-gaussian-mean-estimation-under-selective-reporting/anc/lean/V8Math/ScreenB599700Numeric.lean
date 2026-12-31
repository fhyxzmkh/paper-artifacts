import V8Math.ScreenB599700Data00000
import V8Math.ScreenB599700Data01024
import V8Math.ScreenB599700Data02048
import V8Math.ScreenB599700Data03072
import V8Math.ScreenB599700Data04096
import V8Math.ScreenB599700Data05120
import V8Math.ScreenB599700Data06144
import V8Math.ScreenB599700Data07168
import V8Math.ScreenB599700Data08192
import V8Math.ScreenB599700Data09216
import V8Math.ScreenB599700Data10240
import V8Math.ScreenB599700Data11264
import V8Math.ScreenB599700Data12288
import V8Math.ScreenB599700Data13312
import V8Math.ScreenB599700Data14336
import V8Math.ScreenB599700Data15360

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB599700Rows00000_02048 : List CellEndpoint := screenB599700Rows00000_01024++screenB599700Rows01024_02048
theorem screenB599700Block00000_02048 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00000 screenB599700Boundary02048 screenB599700Rows00000_02048 :=
  screenB599700Block00000_01024.append screenB599700Block01024_02048

def screenB599700Rows02048_04096 : List CellEndpoint := screenB599700Rows02048_03072++screenB599700Rows03072_04096
theorem screenB599700Block02048_04096 : GridCertificateBlock screenB599700Parameters screenB599700Boundary02048 screenB599700Boundary04096 screenB599700Rows02048_04096 :=
  screenB599700Block02048_03072.append screenB599700Block03072_04096

def screenB599700Rows00000_04096 : List CellEndpoint := screenB599700Rows00000_02048++screenB599700Rows02048_04096
theorem screenB599700Block00000_04096 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00000 screenB599700Boundary04096 screenB599700Rows00000_04096 :=
  screenB599700Block00000_02048.append screenB599700Block02048_04096

def screenB599700Rows04096_06144 : List CellEndpoint := screenB599700Rows04096_05120++screenB599700Rows05120_06144
theorem screenB599700Block04096_06144 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04096 screenB599700Boundary06144 screenB599700Rows04096_06144 :=
  screenB599700Block04096_05120.append screenB599700Block05120_06144

def screenB599700Rows06144_08192 : List CellEndpoint := screenB599700Rows06144_07168++screenB599700Rows07168_08192
theorem screenB599700Block06144_08192 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06144 screenB599700Boundary08192 screenB599700Rows06144_08192 :=
  screenB599700Block06144_07168.append screenB599700Block07168_08192

def screenB599700Rows04096_08192 : List CellEndpoint := screenB599700Rows04096_06144++screenB599700Rows06144_08192
theorem screenB599700Block04096_08192 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04096 screenB599700Boundary08192 screenB599700Rows04096_08192 :=
  screenB599700Block04096_06144.append screenB599700Block06144_08192

def screenB599700Rows00000_08192 : List CellEndpoint := screenB599700Rows00000_04096++screenB599700Rows04096_08192
theorem screenB599700Block00000_08192 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00000 screenB599700Boundary08192 screenB599700Rows00000_08192 :=
  screenB599700Block00000_04096.append screenB599700Block04096_08192

def screenB599700Rows08192_10240 : List CellEndpoint := screenB599700Rows08192_09216++screenB599700Rows09216_10240
theorem screenB599700Block08192_10240 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08192 screenB599700Boundary10240 screenB599700Rows08192_10240 :=
  screenB599700Block08192_09216.append screenB599700Block09216_10240

def screenB599700Rows10240_12288 : List CellEndpoint := screenB599700Rows10240_11264++screenB599700Rows11264_12288
theorem screenB599700Block10240_12288 : GridCertificateBlock screenB599700Parameters screenB599700Boundary10240 screenB599700Boundary12288 screenB599700Rows10240_12288 :=
  screenB599700Block10240_11264.append screenB599700Block11264_12288

def screenB599700Rows08192_12288 : List CellEndpoint := screenB599700Rows08192_10240++screenB599700Rows10240_12288
theorem screenB599700Block08192_12288 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08192 screenB599700Boundary12288 screenB599700Rows08192_12288 :=
  screenB599700Block08192_10240.append screenB599700Block10240_12288

def screenB599700Rows12288_14336 : List CellEndpoint := screenB599700Rows12288_13312++screenB599700Rows13312_14336
theorem screenB599700Block12288_14336 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12288 screenB599700Boundary14336 screenB599700Rows12288_14336 :=
  screenB599700Block12288_13312.append screenB599700Block13312_14336

def screenB599700Rows14336_16384 : List CellEndpoint := screenB599700Rows14336_15360++screenB599700Rows15360_16384
theorem screenB599700Block14336_16384 : GridCertificateBlock screenB599700Parameters screenB599700Boundary14336 screenB599700Boundary16384 screenB599700Rows14336_16384 :=
  screenB599700Block14336_15360.append screenB599700Block15360_16384

def screenB599700Rows12288_16384 : List CellEndpoint := screenB599700Rows12288_14336++screenB599700Rows14336_16384
theorem screenB599700Block12288_16384 : GridCertificateBlock screenB599700Parameters screenB599700Boundary12288 screenB599700Boundary16384 screenB599700Rows12288_16384 :=
  screenB599700Block12288_14336.append screenB599700Block14336_16384

def screenB599700Rows08192_16384 : List CellEndpoint := screenB599700Rows08192_12288++screenB599700Rows12288_16384
theorem screenB599700Block08192_16384 : GridCertificateBlock screenB599700Parameters screenB599700Boundary08192 screenB599700Boundary16384 screenB599700Rows08192_16384 :=
  screenB599700Block08192_12288.append screenB599700Block12288_16384

def screenB599700Rows00000_16384 : List CellEndpoint := screenB599700Rows00000_08192++screenB599700Rows08192_16384
theorem screenB599700Block00000_16384 : GridCertificateBlock screenB599700Parameters screenB599700Boundary00000 screenB599700Boundary16384 screenB599700Rows00000_16384 :=
  screenB599700Block00000_08192.append screenB599700Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenB599700Length : screenB599700Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenB599700Block00000_16384 rfl rfl
theorem screenB599700Cells : checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 0 screenB599700Rows00000_16384 = true :=
  screenB599700Block00000_16384.quantiles
theorem screenB599700Meta : checkEndpointMeta 3128188078290170000 ⟨8000000,8000000⟩ 0 screenB599700Rows00000_16384 = true :=
  screenB599700Block00000_16384.metadata
theorem screenB599700Moments : screenB599700Parameters.cutBounds.Block 491000 28
    (fastRoundedRows 491000 28 0 screenB599700Rows00000_16384) MomentAccumulator.empty
    screenB599700Boundary00000.lowSuffix screenB599700Boundary16384.highPrefix MomentAccumulator.empty :=
  screenB599700Block00000_16384.moments

end V8.RealModel.ScreenGrid
