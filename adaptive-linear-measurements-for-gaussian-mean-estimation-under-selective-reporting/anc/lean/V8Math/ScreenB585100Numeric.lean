import V8Math.ScreenB585100Data00000
import V8Math.ScreenB585100Data01024
import V8Math.ScreenB585100Data02048
import V8Math.ScreenB585100Data03072
import V8Math.ScreenB585100Data04096
import V8Math.ScreenB585100Data05120
import V8Math.ScreenB585100Data06144
import V8Math.ScreenB585100Data07168
import V8Math.ScreenB585100Data08192
import V8Math.ScreenB585100Data09216
import V8Math.ScreenB585100Data10240
import V8Math.ScreenB585100Data11264
import V8Math.ScreenB585100Data12288
import V8Math.ScreenB585100Data13312
import V8Math.ScreenB585100Data14336
import V8Math.ScreenB585100Data15360

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB585100Rows00000_02048 : List CellEndpoint := screenB585100Rows00000_01024++screenB585100Rows01024_02048
theorem screenB585100Block00000_02048 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00000 screenB585100Boundary02048 screenB585100Rows00000_02048 :=
  screenB585100Block00000_01024.append screenB585100Block01024_02048

def screenB585100Rows02048_04096 : List CellEndpoint := screenB585100Rows02048_03072++screenB585100Rows03072_04096
theorem screenB585100Block02048_04096 : GridCertificateBlock screenB585100Parameters screenB585100Boundary02048 screenB585100Boundary04096 screenB585100Rows02048_04096 :=
  screenB585100Block02048_03072.append screenB585100Block03072_04096

def screenB585100Rows00000_04096 : List CellEndpoint := screenB585100Rows00000_02048++screenB585100Rows02048_04096
theorem screenB585100Block00000_04096 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00000 screenB585100Boundary04096 screenB585100Rows00000_04096 :=
  screenB585100Block00000_02048.append screenB585100Block02048_04096

def screenB585100Rows04096_06144 : List CellEndpoint := screenB585100Rows04096_05120++screenB585100Rows05120_06144
theorem screenB585100Block04096_06144 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04096 screenB585100Boundary06144 screenB585100Rows04096_06144 :=
  screenB585100Block04096_05120.append screenB585100Block05120_06144

def screenB585100Rows06144_08192 : List CellEndpoint := screenB585100Rows06144_07168++screenB585100Rows07168_08192
theorem screenB585100Block06144_08192 : GridCertificateBlock screenB585100Parameters screenB585100Boundary06144 screenB585100Boundary08192 screenB585100Rows06144_08192 :=
  screenB585100Block06144_07168.append screenB585100Block07168_08192

def screenB585100Rows04096_08192 : List CellEndpoint := screenB585100Rows04096_06144++screenB585100Rows06144_08192
theorem screenB585100Block04096_08192 : GridCertificateBlock screenB585100Parameters screenB585100Boundary04096 screenB585100Boundary08192 screenB585100Rows04096_08192 :=
  screenB585100Block04096_06144.append screenB585100Block06144_08192

def screenB585100Rows00000_08192 : List CellEndpoint := screenB585100Rows00000_04096++screenB585100Rows04096_08192
theorem screenB585100Block00000_08192 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00000 screenB585100Boundary08192 screenB585100Rows00000_08192 :=
  screenB585100Block00000_04096.append screenB585100Block04096_08192

def screenB585100Rows08192_10240 : List CellEndpoint := screenB585100Rows08192_09216++screenB585100Rows09216_10240
theorem screenB585100Block08192_10240 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08192 screenB585100Boundary10240 screenB585100Rows08192_10240 :=
  screenB585100Block08192_09216.append screenB585100Block09216_10240

def screenB585100Rows10240_12288 : List CellEndpoint := screenB585100Rows10240_11264++screenB585100Rows11264_12288
theorem screenB585100Block10240_12288 : GridCertificateBlock screenB585100Parameters screenB585100Boundary10240 screenB585100Boundary12288 screenB585100Rows10240_12288 :=
  screenB585100Block10240_11264.append screenB585100Block11264_12288

def screenB585100Rows08192_12288 : List CellEndpoint := screenB585100Rows08192_10240++screenB585100Rows10240_12288
theorem screenB585100Block08192_12288 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08192 screenB585100Boundary12288 screenB585100Rows08192_12288 :=
  screenB585100Block08192_10240.append screenB585100Block10240_12288

def screenB585100Rows12288_14336 : List CellEndpoint := screenB585100Rows12288_13312++screenB585100Rows13312_14336
theorem screenB585100Block12288_14336 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12288 screenB585100Boundary14336 screenB585100Rows12288_14336 :=
  screenB585100Block12288_13312.append screenB585100Block13312_14336

def screenB585100Rows14336_16384 : List CellEndpoint := screenB585100Rows14336_15360++screenB585100Rows15360_16384
theorem screenB585100Block14336_16384 : GridCertificateBlock screenB585100Parameters screenB585100Boundary14336 screenB585100Boundary16384 screenB585100Rows14336_16384 :=
  screenB585100Block14336_15360.append screenB585100Block15360_16384

def screenB585100Rows12288_16384 : List CellEndpoint := screenB585100Rows12288_14336++screenB585100Rows14336_16384
theorem screenB585100Block12288_16384 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12288 screenB585100Boundary16384 screenB585100Rows12288_16384 :=
  screenB585100Block12288_14336.append screenB585100Block14336_16384

def screenB585100Rows08192_16384 : List CellEndpoint := screenB585100Rows08192_12288++screenB585100Rows12288_16384
theorem screenB585100Block08192_16384 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08192 screenB585100Boundary16384 screenB585100Rows08192_16384 :=
  screenB585100Block08192_12288.append screenB585100Block12288_16384

def screenB585100Rows00000_16384 : List CellEndpoint := screenB585100Rows00000_08192++screenB585100Rows08192_16384
theorem screenB585100Block00000_16384 : GridCertificateBlock screenB585100Parameters screenB585100Boundary00000 screenB585100Boundary16384 screenB585100Rows00000_16384 :=
  screenB585100Block00000_08192.append screenB585100Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenB585100Length : screenB585100Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenB585100Block00000_16384 rfl rfl
theorem screenB585100Cells : checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 0 screenB585100Rows00000_16384 = true :=
  screenB585100Block00000_16384.quantiles
theorem screenB585100Meta : checkEndpointMeta 3136745278313500000 ⟨8000000,8000000⟩ 0 screenB585100Rows00000_16384 = true :=
  screenB585100Block00000_16384.metadata
theorem screenB585100Moments : screenB585100Parameters.cutBounds.Block 479000 28
    (fastRoundedRows 479000 28 0 screenB585100Rows00000_16384) MomentAccumulator.empty
    screenB585100Boundary00000.lowSuffix screenB585100Boundary16384.highPrefix MomentAccumulator.empty :=
  screenB585100Block00000_16384.moments

end V8.RealModel.ScreenGrid
