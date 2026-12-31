import V8Math.ScreenB577900Data00000
import V8Math.ScreenB577900Data01024
import V8Math.ScreenB577900Data02048
import V8Math.ScreenB577900Data03072
import V8Math.ScreenB577900Data04096
import V8Math.ScreenB577900Data05120
import V8Math.ScreenB577900Data06144
import V8Math.ScreenB577900Data07168
import V8Math.ScreenB577900Data08192
import V8Math.ScreenB577900Data09216
import V8Math.ScreenB577900Data10240
import V8Math.ScreenB577900Data11264
import V8Math.ScreenB577900Data12288
import V8Math.ScreenB577900Data13312
import V8Math.ScreenB577900Data14336
import V8Math.ScreenB577900Data15360

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB577900Rows00000_02048 : List CellEndpoint := screenB577900Rows00000_01024++screenB577900Rows01024_02048
theorem screenB577900Block00000_02048 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00000 screenB577900Boundary02048 screenB577900Rows00000_02048 :=
  screenB577900Block00000_01024.append screenB577900Block01024_02048

def screenB577900Rows02048_04096 : List CellEndpoint := screenB577900Rows02048_03072++screenB577900Rows03072_04096
theorem screenB577900Block02048_04096 : GridCertificateBlock screenB577900Parameters screenB577900Boundary02048 screenB577900Boundary04096 screenB577900Rows02048_04096 :=
  screenB577900Block02048_03072.append screenB577900Block03072_04096

def screenB577900Rows00000_04096 : List CellEndpoint := screenB577900Rows00000_02048++screenB577900Rows02048_04096
theorem screenB577900Block00000_04096 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00000 screenB577900Boundary04096 screenB577900Rows00000_04096 :=
  screenB577900Block00000_02048.append screenB577900Block02048_04096

def screenB577900Rows04096_06144 : List CellEndpoint := screenB577900Rows04096_05120++screenB577900Rows05120_06144
theorem screenB577900Block04096_06144 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04096 screenB577900Boundary06144 screenB577900Rows04096_06144 :=
  screenB577900Block04096_05120.append screenB577900Block05120_06144

def screenB577900Rows06144_08192 : List CellEndpoint := screenB577900Rows06144_07168++screenB577900Rows07168_08192
theorem screenB577900Block06144_08192 : GridCertificateBlock screenB577900Parameters screenB577900Boundary06144 screenB577900Boundary08192 screenB577900Rows06144_08192 :=
  screenB577900Block06144_07168.append screenB577900Block07168_08192

def screenB577900Rows04096_08192 : List CellEndpoint := screenB577900Rows04096_06144++screenB577900Rows06144_08192
theorem screenB577900Block04096_08192 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04096 screenB577900Boundary08192 screenB577900Rows04096_08192 :=
  screenB577900Block04096_06144.append screenB577900Block06144_08192

def screenB577900Rows00000_08192 : List CellEndpoint := screenB577900Rows00000_04096++screenB577900Rows04096_08192
theorem screenB577900Block00000_08192 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00000 screenB577900Boundary08192 screenB577900Rows00000_08192 :=
  screenB577900Block00000_04096.append screenB577900Block04096_08192

def screenB577900Rows08192_10240 : List CellEndpoint := screenB577900Rows08192_09216++screenB577900Rows09216_10240
theorem screenB577900Block08192_10240 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08192 screenB577900Boundary10240 screenB577900Rows08192_10240 :=
  screenB577900Block08192_09216.append screenB577900Block09216_10240

def screenB577900Rows10240_12288 : List CellEndpoint := screenB577900Rows10240_11264++screenB577900Rows11264_12288
theorem screenB577900Block10240_12288 : GridCertificateBlock screenB577900Parameters screenB577900Boundary10240 screenB577900Boundary12288 screenB577900Rows10240_12288 :=
  screenB577900Block10240_11264.append screenB577900Block11264_12288

def screenB577900Rows08192_12288 : List CellEndpoint := screenB577900Rows08192_10240++screenB577900Rows10240_12288
theorem screenB577900Block08192_12288 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08192 screenB577900Boundary12288 screenB577900Rows08192_12288 :=
  screenB577900Block08192_10240.append screenB577900Block10240_12288

def screenB577900Rows12288_14336 : List CellEndpoint := screenB577900Rows12288_13312++screenB577900Rows13312_14336
theorem screenB577900Block12288_14336 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12288 screenB577900Boundary14336 screenB577900Rows12288_14336 :=
  screenB577900Block12288_13312.append screenB577900Block13312_14336

def screenB577900Rows14336_16384 : List CellEndpoint := screenB577900Rows14336_15360++screenB577900Rows15360_16384
theorem screenB577900Block14336_16384 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14336 screenB577900Boundary16384 screenB577900Rows14336_16384 :=
  screenB577900Block14336_15360.append screenB577900Block15360_16384

def screenB577900Rows12288_16384 : List CellEndpoint := screenB577900Rows12288_14336++screenB577900Rows14336_16384
theorem screenB577900Block12288_16384 : GridCertificateBlock screenB577900Parameters screenB577900Boundary12288 screenB577900Boundary16384 screenB577900Rows12288_16384 :=
  screenB577900Block12288_14336.append screenB577900Block14336_16384

def screenB577900Rows08192_16384 : List CellEndpoint := screenB577900Rows08192_12288++screenB577900Rows12288_16384
theorem screenB577900Block08192_16384 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08192 screenB577900Boundary16384 screenB577900Rows08192_16384 :=
  screenB577900Block08192_12288.append screenB577900Block12288_16384

def screenB577900Rows00000_16384 : List CellEndpoint := screenB577900Rows00000_08192++screenB577900Rows08192_16384
theorem screenB577900Block00000_16384 : GridCertificateBlock screenB577900Parameters screenB577900Boundary00000 screenB577900Boundary16384 screenB577900Rows00000_16384 :=
  screenB577900Block00000_08192.append screenB577900Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenB577900Length : screenB577900Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenB577900Block00000_16384 rfl rfl
theorem screenB577900Cells : checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 0 screenB577900Rows00000_16384 = true :=
  screenB577900Block00000_16384.quantiles
theorem screenB577900Meta : checkEndpointMeta 3141158087861290000 ⟨8000000,8000000⟩ 0 screenB577900Rows00000_16384 = true :=
  screenB577900Block00000_16384.metadata
theorem screenB577900Moments : screenB577900Parameters.cutBounds.Block 473000 28
    (fastRoundedRows 473000 28 0 screenB577900Rows00000_16384) MomentAccumulator.empty
    screenB577900Boundary00000.lowSuffix screenB577900Boundary16384.highPrefix MomentAccumulator.empty :=
  screenB577900Block00000_16384.moments

end V8.RealModel.ScreenGrid
