import V8Math.ScreenB531900Data00000
import V8Math.ScreenB531900Data01024
import V8Math.ScreenB531900Data02048
import V8Math.ScreenB531900Data03072
import V8Math.ScreenB531900Data04096
import V8Math.ScreenB531900Data05120
import V8Math.ScreenB531900Data06144
import V8Math.ScreenB531900Data07168
import V8Math.ScreenB531900Data08192
import V8Math.ScreenB531900Data09216
import V8Math.ScreenB531900Data10240
import V8Math.ScreenB531900Data11264
import V8Math.ScreenB531900Data12288
import V8Math.ScreenB531900Data13312
import V8Math.ScreenB531900Data14336
import V8Math.ScreenB531900Data15360

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB531900Rows00000_02048 : List CellEndpoint := screenB531900Rows00000_01024++screenB531900Rows01024_02048
theorem screenB531900Block00000_02048 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00000 screenB531900Boundary02048 screenB531900Rows00000_02048 :=
  screenB531900Block00000_01024.append screenB531900Block01024_02048

def screenB531900Rows02048_04096 : List CellEndpoint := screenB531900Rows02048_03072++screenB531900Rows03072_04096
theorem screenB531900Block02048_04096 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02048 screenB531900Boundary04096 screenB531900Rows02048_04096 :=
  screenB531900Block02048_03072.append screenB531900Block03072_04096

def screenB531900Rows00000_04096 : List CellEndpoint := screenB531900Rows00000_02048++screenB531900Rows02048_04096
theorem screenB531900Block00000_04096 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00000 screenB531900Boundary04096 screenB531900Rows00000_04096 :=
  screenB531900Block00000_02048.append screenB531900Block02048_04096

def screenB531900Rows04096_06144 : List CellEndpoint := screenB531900Rows04096_05120++screenB531900Rows05120_06144
theorem screenB531900Block04096_06144 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04096 screenB531900Boundary06144 screenB531900Rows04096_06144 :=
  screenB531900Block04096_05120.append screenB531900Block05120_06144

def screenB531900Rows06144_08192 : List CellEndpoint := screenB531900Rows06144_07168++screenB531900Rows07168_08192
theorem screenB531900Block06144_08192 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06144 screenB531900Boundary08192 screenB531900Rows06144_08192 :=
  screenB531900Block06144_07168.append screenB531900Block07168_08192

def screenB531900Rows04096_08192 : List CellEndpoint := screenB531900Rows04096_06144++screenB531900Rows06144_08192
theorem screenB531900Block04096_08192 : GridCertificateBlock screenB531900Parameters screenB531900Boundary04096 screenB531900Boundary08192 screenB531900Rows04096_08192 :=
  screenB531900Block04096_06144.append screenB531900Block06144_08192

def screenB531900Rows00000_08192 : List CellEndpoint := screenB531900Rows00000_04096++screenB531900Rows04096_08192
theorem screenB531900Block00000_08192 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00000 screenB531900Boundary08192 screenB531900Rows00000_08192 :=
  screenB531900Block00000_04096.append screenB531900Block04096_08192

def screenB531900Rows08192_10240 : List CellEndpoint := screenB531900Rows08192_09216++screenB531900Rows09216_10240
theorem screenB531900Block08192_10240 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08192 screenB531900Boundary10240 screenB531900Rows08192_10240 :=
  screenB531900Block08192_09216.append screenB531900Block09216_10240

def screenB531900Rows10240_12288 : List CellEndpoint := screenB531900Rows10240_11264++screenB531900Rows11264_12288
theorem screenB531900Block10240_12288 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10240 screenB531900Boundary12288 screenB531900Rows10240_12288 :=
  screenB531900Block10240_11264.append screenB531900Block11264_12288

def screenB531900Rows08192_12288 : List CellEndpoint := screenB531900Rows08192_10240++screenB531900Rows10240_12288
theorem screenB531900Block08192_12288 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08192 screenB531900Boundary12288 screenB531900Rows08192_12288 :=
  screenB531900Block08192_10240.append screenB531900Block10240_12288

def screenB531900Rows12288_14336 : List CellEndpoint := screenB531900Rows12288_13312++screenB531900Rows13312_14336
theorem screenB531900Block12288_14336 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12288 screenB531900Boundary14336 screenB531900Rows12288_14336 :=
  screenB531900Block12288_13312.append screenB531900Block13312_14336

def screenB531900Rows14336_16384 : List CellEndpoint := screenB531900Rows14336_15360++screenB531900Rows15360_16384
theorem screenB531900Block14336_16384 : GridCertificateBlock screenB531900Parameters screenB531900Boundary14336 screenB531900Boundary16384 screenB531900Rows14336_16384 :=
  screenB531900Block14336_15360.append screenB531900Block15360_16384

def screenB531900Rows12288_16384 : List CellEndpoint := screenB531900Rows12288_14336++screenB531900Rows14336_16384
theorem screenB531900Block12288_16384 : GridCertificateBlock screenB531900Parameters screenB531900Boundary12288 screenB531900Boundary16384 screenB531900Rows12288_16384 :=
  screenB531900Block12288_14336.append screenB531900Block14336_16384

def screenB531900Rows08192_16384 : List CellEndpoint := screenB531900Rows08192_12288++screenB531900Rows12288_16384
theorem screenB531900Block08192_16384 : GridCertificateBlock screenB531900Parameters screenB531900Boundary08192 screenB531900Boundary16384 screenB531900Rows08192_16384 :=
  screenB531900Block08192_12288.append screenB531900Block12288_16384

def screenB531900Rows00000_16384 : List CellEndpoint := screenB531900Rows00000_08192++screenB531900Rows08192_16384
theorem screenB531900Block00000_16384 : GridCertificateBlock screenB531900Parameters screenB531900Boundary00000 screenB531900Boundary16384 screenB531900Rows00000_16384 :=
  screenB531900Block00000_08192.append screenB531900Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenB531900Length : screenB531900Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenB531900Block00000_16384 rfl rfl
theorem screenB531900Cells : checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 0 screenB531900Rows00000_16384 = true :=
  screenB531900Block00000_16384.quantiles
theorem screenB531900Meta : checkEndpointMeta 3171263971004850000 ⟨8000000,8000000⟩ 0 screenB531900Rows00000_16384 = true :=
  screenB531900Block00000_16384.metadata
theorem screenB531900Moments : screenB531900Parameters.cutBounds.Block 435000 28
    (fastRoundedRows 435000 28 0 screenB531900Rows00000_16384) MomentAccumulator.empty
    screenB531900Boundary00000.lowSuffix screenB531900Boundary16384.highPrefix MomentAccumulator.empty :=
  screenB531900Block00000_16384.moments

end V8.RealModel.ScreenGrid
