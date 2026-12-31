import V8Math.ScreenB564600Data00000
import V8Math.ScreenB564600Data01024
import V8Math.ScreenB564600Data02048
import V8Math.ScreenB564600Data03072
import V8Math.ScreenB564600Data04096
import V8Math.ScreenB564600Data05120
import V8Math.ScreenB564600Data06144
import V8Math.ScreenB564600Data07168
import V8Math.ScreenB564600Data08192
import V8Math.ScreenB564600Data09216
import V8Math.ScreenB564600Data10240
import V8Math.ScreenB564600Data11264
import V8Math.ScreenB564600Data12288
import V8Math.ScreenB564600Data13312
import V8Math.ScreenB564600Data14336
import V8Math.ScreenB564600Data15360

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB564600Rows00000_02048 : List CellEndpoint := screenB564600Rows00000_01024++screenB564600Rows01024_02048
theorem screenB564600Block00000_02048 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00000 screenB564600Boundary02048 screenB564600Rows00000_02048 :=
  screenB564600Block00000_01024.append screenB564600Block01024_02048

def screenB564600Rows02048_04096 : List CellEndpoint := screenB564600Rows02048_03072++screenB564600Rows03072_04096
theorem screenB564600Block02048_04096 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02048 screenB564600Boundary04096 screenB564600Rows02048_04096 :=
  screenB564600Block02048_03072.append screenB564600Block03072_04096

def screenB564600Rows00000_04096 : List CellEndpoint := screenB564600Rows00000_02048++screenB564600Rows02048_04096
theorem screenB564600Block00000_04096 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00000 screenB564600Boundary04096 screenB564600Rows00000_04096 :=
  screenB564600Block00000_02048.append screenB564600Block02048_04096

def screenB564600Rows04096_06144 : List CellEndpoint := screenB564600Rows04096_05120++screenB564600Rows05120_06144
theorem screenB564600Block04096_06144 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04096 screenB564600Boundary06144 screenB564600Rows04096_06144 :=
  screenB564600Block04096_05120.append screenB564600Block05120_06144

def screenB564600Rows06144_08192 : List CellEndpoint := screenB564600Rows06144_07168++screenB564600Rows07168_08192
theorem screenB564600Block06144_08192 : GridCertificateBlock screenB564600Parameters screenB564600Boundary06144 screenB564600Boundary08192 screenB564600Rows06144_08192 :=
  screenB564600Block06144_07168.append screenB564600Block07168_08192

def screenB564600Rows04096_08192 : List CellEndpoint := screenB564600Rows04096_06144++screenB564600Rows06144_08192
theorem screenB564600Block04096_08192 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04096 screenB564600Boundary08192 screenB564600Rows04096_08192 :=
  screenB564600Block04096_06144.append screenB564600Block06144_08192

def screenB564600Rows00000_08192 : List CellEndpoint := screenB564600Rows00000_04096++screenB564600Rows04096_08192
theorem screenB564600Block00000_08192 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00000 screenB564600Boundary08192 screenB564600Rows00000_08192 :=
  screenB564600Block00000_04096.append screenB564600Block04096_08192

def screenB564600Rows08192_10240 : List CellEndpoint := screenB564600Rows08192_09216++screenB564600Rows09216_10240
theorem screenB564600Block08192_10240 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08192 screenB564600Boundary10240 screenB564600Rows08192_10240 :=
  screenB564600Block08192_09216.append screenB564600Block09216_10240

def screenB564600Rows10240_12288 : List CellEndpoint := screenB564600Rows10240_11264++screenB564600Rows11264_12288
theorem screenB564600Block10240_12288 : GridCertificateBlock screenB564600Parameters screenB564600Boundary10240 screenB564600Boundary12288 screenB564600Rows10240_12288 :=
  screenB564600Block10240_11264.append screenB564600Block11264_12288

def screenB564600Rows08192_12288 : List CellEndpoint := screenB564600Rows08192_10240++screenB564600Rows10240_12288
theorem screenB564600Block08192_12288 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08192 screenB564600Boundary12288 screenB564600Rows08192_12288 :=
  screenB564600Block08192_10240.append screenB564600Block10240_12288

def screenB564600Rows12288_14336 : List CellEndpoint := screenB564600Rows12288_13312++screenB564600Rows13312_14336
theorem screenB564600Block12288_14336 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12288 screenB564600Boundary14336 screenB564600Rows12288_14336 :=
  screenB564600Block12288_13312.append screenB564600Block13312_14336

def screenB564600Rows14336_16384 : List CellEndpoint := screenB564600Rows14336_15360++screenB564600Rows15360_16384
theorem screenB564600Block14336_16384 : GridCertificateBlock screenB564600Parameters screenB564600Boundary14336 screenB564600Boundary16384 screenB564600Rows14336_16384 :=
  screenB564600Block14336_15360.append screenB564600Block15360_16384

def screenB564600Rows12288_16384 : List CellEndpoint := screenB564600Rows12288_14336++screenB564600Rows14336_16384
theorem screenB564600Block12288_16384 : GridCertificateBlock screenB564600Parameters screenB564600Boundary12288 screenB564600Boundary16384 screenB564600Rows12288_16384 :=
  screenB564600Block12288_14336.append screenB564600Block14336_16384

def screenB564600Rows08192_16384 : List CellEndpoint := screenB564600Rows08192_12288++screenB564600Rows12288_16384
theorem screenB564600Block08192_16384 : GridCertificateBlock screenB564600Parameters screenB564600Boundary08192 screenB564600Boundary16384 screenB564600Rows08192_16384 :=
  screenB564600Block08192_12288.append screenB564600Block12288_16384

def screenB564600Rows00000_16384 : List CellEndpoint := screenB564600Rows00000_08192++screenB564600Rows08192_16384
theorem screenB564600Block00000_16384 : GridCertificateBlock screenB564600Parameters screenB564600Boundary00000 screenB564600Boundary16384 screenB564600Rows00000_16384 :=
  screenB564600Block00000_08192.append screenB564600Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenB564600Length : screenB564600Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenB564600Block00000_16384 rfl rfl
theorem screenB564600Cells : checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 0 screenB564600Rows00000_16384 = true :=
  screenB564600Block00000_16384.quantiles
theorem screenB564600Meta : checkEndpointMeta 3149489815863930000 ⟨8000000,8000000⟩ 0 screenB564600Rows00000_16384 = true :=
  screenB564600Block00000_16384.metadata
theorem screenB564600Moments : screenB564600Parameters.cutBounds.Block 462000 28
    (fastRoundedRows 462000 28 0 screenB564600Rows00000_16384) MomentAccumulator.empty
    screenB564600Boundary00000.lowSuffix screenB564600Boundary16384.highPrefix MomentAccumulator.empty :=
  screenB564600Block00000_16384.moments

end V8.RealModel.ScreenGrid
