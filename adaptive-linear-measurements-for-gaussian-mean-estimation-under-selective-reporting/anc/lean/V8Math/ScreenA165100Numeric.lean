import V8Math.ScreenA165100Data00000
import V8Math.ScreenA165100Data00512
import V8Math.ScreenA165100Data01024
import V8Math.ScreenA165100Data01536
import V8Math.ScreenA165100Data02048
import V8Math.ScreenA165100Data02560
import V8Math.ScreenA165100Data03072
import V8Math.ScreenA165100Data03584
import V8Math.ScreenA165100Data04096
import V8Math.ScreenA165100Data04608
import V8Math.ScreenA165100Data05120
import V8Math.ScreenA165100Data05632
import V8Math.ScreenA165100Data06144
import V8Math.ScreenA165100Data06656
import V8Math.ScreenA165100Data07168
import V8Math.ScreenA165100Data07680
import V8Math.ScreenA165100Data08192
import V8Math.ScreenA165100Data08704
import V8Math.ScreenA165100Data09216
import V8Math.ScreenA165100Data09728
import V8Math.ScreenA165100Data10240
import V8Math.ScreenA165100Data10752
import V8Math.ScreenA165100Data11264
import V8Math.ScreenA165100Data11776
import V8Math.ScreenA165100Data12288
import V8Math.ScreenA165100Data12800
import V8Math.ScreenA165100Data13312
import V8Math.ScreenA165100Data13824
import V8Math.ScreenA165100Data14336
import V8Math.ScreenA165100Data14848
import V8Math.ScreenA165100Data15360
import V8Math.ScreenA165100Data15872

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA165100Rows00000_01024 : List CellEndpoint := screenA165100Rows00000_00512++screenA165100Rows00512_01024
theorem screenA165100Block00000_01024 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00000 screenA165100Boundary01024 screenA165100Rows00000_01024 :=
  screenA165100Block00000_00512.append screenA165100Block00512_01024

def screenA165100Rows01024_02048 : List CellEndpoint := screenA165100Rows01024_01536++screenA165100Rows01536_02048
theorem screenA165100Block01024_02048 : GridCertificateBlock screenA165100Parameters screenA165100Boundary01024 screenA165100Boundary02048 screenA165100Rows01024_02048 :=
  screenA165100Block01024_01536.append screenA165100Block01536_02048

def screenA165100Rows00000_02048 : List CellEndpoint := screenA165100Rows00000_01024++screenA165100Rows01024_02048
theorem screenA165100Block00000_02048 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00000 screenA165100Boundary02048 screenA165100Rows00000_02048 :=
  screenA165100Block00000_01024.append screenA165100Block01024_02048

def screenA165100Rows02048_03072 : List CellEndpoint := screenA165100Rows02048_02560++screenA165100Rows02560_03072
theorem screenA165100Block02048_03072 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02048 screenA165100Boundary03072 screenA165100Rows02048_03072 :=
  screenA165100Block02048_02560.append screenA165100Block02560_03072

def screenA165100Rows03072_04096 : List CellEndpoint := screenA165100Rows03072_03584++screenA165100Rows03584_04096
theorem screenA165100Block03072_04096 : GridCertificateBlock screenA165100Parameters screenA165100Boundary03072 screenA165100Boundary04096 screenA165100Rows03072_04096 :=
  screenA165100Block03072_03584.append screenA165100Block03584_04096

def screenA165100Rows02048_04096 : List CellEndpoint := screenA165100Rows02048_03072++screenA165100Rows03072_04096
theorem screenA165100Block02048_04096 : GridCertificateBlock screenA165100Parameters screenA165100Boundary02048 screenA165100Boundary04096 screenA165100Rows02048_04096 :=
  screenA165100Block02048_03072.append screenA165100Block03072_04096

def screenA165100Rows00000_04096 : List CellEndpoint := screenA165100Rows00000_02048++screenA165100Rows02048_04096
theorem screenA165100Block00000_04096 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00000 screenA165100Boundary04096 screenA165100Rows00000_04096 :=
  screenA165100Block00000_02048.append screenA165100Block02048_04096

def screenA165100Rows04096_05120 : List CellEndpoint := screenA165100Rows04096_04608++screenA165100Rows04608_05120
theorem screenA165100Block04096_05120 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04096 screenA165100Boundary05120 screenA165100Rows04096_05120 :=
  screenA165100Block04096_04608.append screenA165100Block04608_05120

def screenA165100Rows05120_06144 : List CellEndpoint := screenA165100Rows05120_05632++screenA165100Rows05632_06144
theorem screenA165100Block05120_06144 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05120 screenA165100Boundary06144 screenA165100Rows05120_06144 :=
  screenA165100Block05120_05632.append screenA165100Block05632_06144

def screenA165100Rows04096_06144 : List CellEndpoint := screenA165100Rows04096_05120++screenA165100Rows05120_06144
theorem screenA165100Block04096_06144 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04096 screenA165100Boundary06144 screenA165100Rows04096_06144 :=
  screenA165100Block04096_05120.append screenA165100Block05120_06144

def screenA165100Rows06144_07168 : List CellEndpoint := screenA165100Rows06144_06656++screenA165100Rows06656_07168
theorem screenA165100Block06144_07168 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06144 screenA165100Boundary07168 screenA165100Rows06144_07168 :=
  screenA165100Block06144_06656.append screenA165100Block06656_07168

def screenA165100Rows07168_08192 : List CellEndpoint := screenA165100Rows07168_07680++screenA165100Rows07680_08192
theorem screenA165100Block07168_08192 : GridCertificateBlock screenA165100Parameters screenA165100Boundary07168 screenA165100Boundary08192 screenA165100Rows07168_08192 :=
  screenA165100Block07168_07680.append screenA165100Block07680_08192

def screenA165100Rows06144_08192 : List CellEndpoint := screenA165100Rows06144_07168++screenA165100Rows07168_08192
theorem screenA165100Block06144_08192 : GridCertificateBlock screenA165100Parameters screenA165100Boundary06144 screenA165100Boundary08192 screenA165100Rows06144_08192 :=
  screenA165100Block06144_07168.append screenA165100Block07168_08192

def screenA165100Rows04096_08192 : List CellEndpoint := screenA165100Rows04096_06144++screenA165100Rows06144_08192
theorem screenA165100Block04096_08192 : GridCertificateBlock screenA165100Parameters screenA165100Boundary04096 screenA165100Boundary08192 screenA165100Rows04096_08192 :=
  screenA165100Block04096_06144.append screenA165100Block06144_08192

def screenA165100Rows00000_08192 : List CellEndpoint := screenA165100Rows00000_04096++screenA165100Rows04096_08192
theorem screenA165100Block00000_08192 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00000 screenA165100Boundary08192 screenA165100Rows00000_08192 :=
  screenA165100Block00000_04096.append screenA165100Block04096_08192

def screenA165100Rows08192_09216 : List CellEndpoint := screenA165100Rows08192_08704++screenA165100Rows08704_09216
theorem screenA165100Block08192_09216 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08192 screenA165100Boundary09216 screenA165100Rows08192_09216 :=
  screenA165100Block08192_08704.append screenA165100Block08704_09216

def screenA165100Rows09216_10240 : List CellEndpoint := screenA165100Rows09216_09728++screenA165100Rows09728_10240
theorem screenA165100Block09216_10240 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09216 screenA165100Boundary10240 screenA165100Rows09216_10240 :=
  screenA165100Block09216_09728.append screenA165100Block09728_10240

def screenA165100Rows08192_10240 : List CellEndpoint := screenA165100Rows08192_09216++screenA165100Rows09216_10240
theorem screenA165100Block08192_10240 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08192 screenA165100Boundary10240 screenA165100Rows08192_10240 :=
  screenA165100Block08192_09216.append screenA165100Block09216_10240

def screenA165100Rows10240_11264 : List CellEndpoint := screenA165100Rows10240_10752++screenA165100Rows10752_11264
theorem screenA165100Block10240_11264 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10240 screenA165100Boundary11264 screenA165100Rows10240_11264 :=
  screenA165100Block10240_10752.append screenA165100Block10752_11264

def screenA165100Rows11264_12288 : List CellEndpoint := screenA165100Rows11264_11776++screenA165100Rows11776_12288
theorem screenA165100Block11264_12288 : GridCertificateBlock screenA165100Parameters screenA165100Boundary11264 screenA165100Boundary12288 screenA165100Rows11264_12288 :=
  screenA165100Block11264_11776.append screenA165100Block11776_12288

def screenA165100Rows10240_12288 : List CellEndpoint := screenA165100Rows10240_11264++screenA165100Rows11264_12288
theorem screenA165100Block10240_12288 : GridCertificateBlock screenA165100Parameters screenA165100Boundary10240 screenA165100Boundary12288 screenA165100Rows10240_12288 :=
  screenA165100Block10240_11264.append screenA165100Block11264_12288

def screenA165100Rows08192_12288 : List CellEndpoint := screenA165100Rows08192_10240++screenA165100Rows10240_12288
theorem screenA165100Block08192_12288 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08192 screenA165100Boundary12288 screenA165100Rows08192_12288 :=
  screenA165100Block08192_10240.append screenA165100Block10240_12288

def screenA165100Rows12288_13312 : List CellEndpoint := screenA165100Rows12288_12800++screenA165100Rows12800_13312
theorem screenA165100Block12288_13312 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12288 screenA165100Boundary13312 screenA165100Rows12288_13312 :=
  screenA165100Block12288_12800.append screenA165100Block12800_13312

def screenA165100Rows13312_14336 : List CellEndpoint := screenA165100Rows13312_13824++screenA165100Rows13824_14336
theorem screenA165100Block13312_14336 : GridCertificateBlock screenA165100Parameters screenA165100Boundary13312 screenA165100Boundary14336 screenA165100Rows13312_14336 :=
  screenA165100Block13312_13824.append screenA165100Block13824_14336

def screenA165100Rows12288_14336 : List CellEndpoint := screenA165100Rows12288_13312++screenA165100Rows13312_14336
theorem screenA165100Block12288_14336 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12288 screenA165100Boundary14336 screenA165100Rows12288_14336 :=
  screenA165100Block12288_13312.append screenA165100Block13312_14336

def screenA165100Rows14336_15360 : List CellEndpoint := screenA165100Rows14336_14848++screenA165100Rows14848_15360
theorem screenA165100Block14336_15360 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14336 screenA165100Boundary15360 screenA165100Rows14336_15360 :=
  screenA165100Block14336_14848.append screenA165100Block14848_15360

def screenA165100Rows15360_16384 : List CellEndpoint := screenA165100Rows15360_15872++screenA165100Rows15872_16384
theorem screenA165100Block15360_16384 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15360 screenA165100Boundary16384 screenA165100Rows15360_16384 :=
  screenA165100Block15360_15872.append screenA165100Block15872_16384

def screenA165100Rows14336_16384 : List CellEndpoint := screenA165100Rows14336_15360++screenA165100Rows15360_16384
theorem screenA165100Block14336_16384 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14336 screenA165100Boundary16384 screenA165100Rows14336_16384 :=
  screenA165100Block14336_15360.append screenA165100Block15360_16384

def screenA165100Rows12288_16384 : List CellEndpoint := screenA165100Rows12288_14336++screenA165100Rows14336_16384
theorem screenA165100Block12288_16384 : GridCertificateBlock screenA165100Parameters screenA165100Boundary12288 screenA165100Boundary16384 screenA165100Rows12288_16384 :=
  screenA165100Block12288_14336.append screenA165100Block14336_16384

def screenA165100Rows08192_16384 : List CellEndpoint := screenA165100Rows08192_12288++screenA165100Rows12288_16384
theorem screenA165100Block08192_16384 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08192 screenA165100Boundary16384 screenA165100Rows08192_16384 :=
  screenA165100Block08192_12288.append screenA165100Block12288_16384

def screenA165100Rows00000_16384 : List CellEndpoint := screenA165100Rows00000_08192++screenA165100Rows08192_16384
theorem screenA165100Block00000_16384 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00000 screenA165100Boundary16384 screenA165100Rows00000_16384 :=
  screenA165100Block00000_08192.append screenA165100Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenA165100Length : screenA165100Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenA165100Block00000_16384 rfl rfl
theorem screenA165100Cells : checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 0 screenA165100Rows00000_16384 = true :=
  screenA165100Block00000_16384.quantiles
theorem screenA165100Meta : checkEndpointMeta 3485840386918960000 ⟨8000000,8000000⟩ 0 screenA165100Rows00000_16384 = true :=
  screenA165100Block00000_16384.metadata
theorem screenA165100Moments : screenA165100Parameters.cutBounds.Block 126000 24
    (fastRoundedRows 126000 24 0 screenA165100Rows00000_16384) MomentAccumulator.empty
    screenA165100Boundary00000.lowSuffix screenA165100Boundary16384.highPrefix MomentAccumulator.empty :=
  screenA165100Block00000_16384.moments

end V8.RealModel.ScreenGrid
