import V8Math.ScreenB570600Data00000
import V8Math.ScreenB570600Data01024
import V8Math.ScreenB570600Data02048
import V8Math.ScreenB570600Data03072
import V8Math.ScreenB570600Data04096
import V8Math.ScreenB570600Data05120
import V8Math.ScreenB570600Data06144
import V8Math.ScreenB570600Data07168
import V8Math.ScreenB570600Data08192
import V8Math.ScreenB570600Data09216
import V8Math.ScreenB570600Data10240
import V8Math.ScreenB570600Data11264
import V8Math.ScreenB570600Data12288
import V8Math.ScreenB570600Data13312
import V8Math.ScreenB570600Data14336
import V8Math.ScreenB570600Data15360

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB570600Rows00000_02048 : List CellEndpoint := screenB570600Rows00000_01024++screenB570600Rows01024_02048
theorem screenB570600Block00000_02048 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00000 screenB570600Boundary02048 screenB570600Rows00000_02048 :=
  screenB570600Block00000_01024.append screenB570600Block01024_02048

def screenB570600Rows02048_04096 : List CellEndpoint := screenB570600Rows02048_03072++screenB570600Rows03072_04096
theorem screenB570600Block02048_04096 : GridCertificateBlock screenB570600Parameters screenB570600Boundary02048 screenB570600Boundary04096 screenB570600Rows02048_04096 :=
  screenB570600Block02048_03072.append screenB570600Block03072_04096

def screenB570600Rows00000_04096 : List CellEndpoint := screenB570600Rows00000_02048++screenB570600Rows02048_04096
theorem screenB570600Block00000_04096 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00000 screenB570600Boundary04096 screenB570600Rows00000_04096 :=
  screenB570600Block00000_02048.append screenB570600Block02048_04096

def screenB570600Rows04096_06144 : List CellEndpoint := screenB570600Rows04096_05120++screenB570600Rows05120_06144
theorem screenB570600Block04096_06144 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04096 screenB570600Boundary06144 screenB570600Rows04096_06144 :=
  screenB570600Block04096_05120.append screenB570600Block05120_06144

def screenB570600Rows06144_08192 : List CellEndpoint := screenB570600Rows06144_07168++screenB570600Rows07168_08192
theorem screenB570600Block06144_08192 : GridCertificateBlock screenB570600Parameters screenB570600Boundary06144 screenB570600Boundary08192 screenB570600Rows06144_08192 :=
  screenB570600Block06144_07168.append screenB570600Block07168_08192

def screenB570600Rows04096_08192 : List CellEndpoint := screenB570600Rows04096_06144++screenB570600Rows06144_08192
theorem screenB570600Block04096_08192 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04096 screenB570600Boundary08192 screenB570600Rows04096_08192 :=
  screenB570600Block04096_06144.append screenB570600Block06144_08192

def screenB570600Rows00000_08192 : List CellEndpoint := screenB570600Rows00000_04096++screenB570600Rows04096_08192
theorem screenB570600Block00000_08192 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00000 screenB570600Boundary08192 screenB570600Rows00000_08192 :=
  screenB570600Block00000_04096.append screenB570600Block04096_08192

def screenB570600Rows08192_10240 : List CellEndpoint := screenB570600Rows08192_09216++screenB570600Rows09216_10240
theorem screenB570600Block08192_10240 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08192 screenB570600Boundary10240 screenB570600Rows08192_10240 :=
  screenB570600Block08192_09216.append screenB570600Block09216_10240

def screenB570600Rows10240_12288 : List CellEndpoint := screenB570600Rows10240_11264++screenB570600Rows11264_12288
theorem screenB570600Block10240_12288 : GridCertificateBlock screenB570600Parameters screenB570600Boundary10240 screenB570600Boundary12288 screenB570600Rows10240_12288 :=
  screenB570600Block10240_11264.append screenB570600Block11264_12288

def screenB570600Rows08192_12288 : List CellEndpoint := screenB570600Rows08192_10240++screenB570600Rows10240_12288
theorem screenB570600Block08192_12288 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08192 screenB570600Boundary12288 screenB570600Rows08192_12288 :=
  screenB570600Block08192_10240.append screenB570600Block10240_12288

def screenB570600Rows12288_14336 : List CellEndpoint := screenB570600Rows12288_13312++screenB570600Rows13312_14336
theorem screenB570600Block12288_14336 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12288 screenB570600Boundary14336 screenB570600Rows12288_14336 :=
  screenB570600Block12288_13312.append screenB570600Block13312_14336

def screenB570600Rows14336_16384 : List CellEndpoint := screenB570600Rows14336_15360++screenB570600Rows15360_16384
theorem screenB570600Block14336_16384 : GridCertificateBlock screenB570600Parameters screenB570600Boundary14336 screenB570600Boundary16384 screenB570600Rows14336_16384 :=
  screenB570600Block14336_15360.append screenB570600Block15360_16384

def screenB570600Rows12288_16384 : List CellEndpoint := screenB570600Rows12288_14336++screenB570600Rows14336_16384
theorem screenB570600Block12288_16384 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12288 screenB570600Boundary16384 screenB570600Rows12288_16384 :=
  screenB570600Block12288_14336.append screenB570600Block14336_16384

def screenB570600Rows08192_16384 : List CellEndpoint := screenB570600Rows08192_12288++screenB570600Rows12288_16384
theorem screenB570600Block08192_16384 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08192 screenB570600Boundary16384 screenB570600Rows08192_16384 :=
  screenB570600Block08192_12288.append screenB570600Block12288_16384

def screenB570600Rows00000_16384 : List CellEndpoint := screenB570600Rows00000_08192++screenB570600Rows08192_16384
theorem screenB570600Block00000_16384 : GridCertificateBlock screenB570600Parameters screenB570600Boundary00000 screenB570600Boundary16384 screenB570600Rows00000_16384 :=
  screenB570600Block00000_08192.append screenB570600Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenB570600Length : screenB570600Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenB570600Block00000_16384 rfl rfl
theorem screenB570600Cells : checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 0 screenB570600Rows00000_16384 = true :=
  screenB570600Block00000_16384.quantiles
theorem screenB570600Meta : checkEndpointMeta 3145667528275090000 ⟨8000000,8000000⟩ 0 screenB570600Rows00000_16384 = true :=
  screenB570600Block00000_16384.metadata
theorem screenB570600Moments : screenB570600Parameters.cutBounds.Block 467000 28
    (fastRoundedRows 467000 28 0 screenB570600Rows00000_16384) MomentAccumulator.empty
    screenB570600Boundary00000.lowSuffix screenB570600Boundary16384.highPrefix MomentAccumulator.empty :=
  screenB570600Block00000_16384.moments

end V8.RealModel.ScreenGrid
