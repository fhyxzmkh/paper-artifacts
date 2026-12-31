import V8Math.ScreenA121100Data00000
import V8Math.ScreenA121100Data00512
import V8Math.ScreenA121100Data01024
import V8Math.ScreenA121100Data01536
import V8Math.ScreenA121100Data02048
import V8Math.ScreenA121100Data02560
import V8Math.ScreenA121100Data03072
import V8Math.ScreenA121100Data03584
import V8Math.ScreenA121100Data04096
import V8Math.ScreenA121100Data04608
import V8Math.ScreenA121100Data05120
import V8Math.ScreenA121100Data05632
import V8Math.ScreenA121100Data06144
import V8Math.ScreenA121100Data06656
import V8Math.ScreenA121100Data07168
import V8Math.ScreenA121100Data07680
import V8Math.ScreenA121100Data08192
import V8Math.ScreenA121100Data08704
import V8Math.ScreenA121100Data09216
import V8Math.ScreenA121100Data09728
import V8Math.ScreenA121100Data10240
import V8Math.ScreenA121100Data10752
import V8Math.ScreenA121100Data11264
import V8Math.ScreenA121100Data11776
import V8Math.ScreenA121100Data12288
import V8Math.ScreenA121100Data12800
import V8Math.ScreenA121100Data13312
import V8Math.ScreenA121100Data13824
import V8Math.ScreenA121100Data14336
import V8Math.ScreenA121100Data14848
import V8Math.ScreenA121100Data15360
import V8Math.ScreenA121100Data15872

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA121100Rows00000_01024 : List CellEndpoint := screenA121100Rows00000_00512++screenA121100Rows00512_01024
theorem screenA121100Block00000_01024 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00000 screenA121100Boundary01024 screenA121100Rows00000_01024 :=
  screenA121100Block00000_00512.append screenA121100Block00512_01024

def screenA121100Rows01024_02048 : List CellEndpoint := screenA121100Rows01024_01536++screenA121100Rows01536_02048
theorem screenA121100Block01024_02048 : GridCertificateBlock screenA121100Parameters screenA121100Boundary01024 screenA121100Boundary02048 screenA121100Rows01024_02048 :=
  screenA121100Block01024_01536.append screenA121100Block01536_02048

def screenA121100Rows00000_02048 : List CellEndpoint := screenA121100Rows00000_01024++screenA121100Rows01024_02048
theorem screenA121100Block00000_02048 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00000 screenA121100Boundary02048 screenA121100Rows00000_02048 :=
  screenA121100Block00000_01024.append screenA121100Block01024_02048

def screenA121100Rows02048_03072 : List CellEndpoint := screenA121100Rows02048_02560++screenA121100Rows02560_03072
theorem screenA121100Block02048_03072 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02048 screenA121100Boundary03072 screenA121100Rows02048_03072 :=
  screenA121100Block02048_02560.append screenA121100Block02560_03072

def screenA121100Rows03072_04096 : List CellEndpoint := screenA121100Rows03072_03584++screenA121100Rows03584_04096
theorem screenA121100Block03072_04096 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03072 screenA121100Boundary04096 screenA121100Rows03072_04096 :=
  screenA121100Block03072_03584.append screenA121100Block03584_04096

def screenA121100Rows02048_04096 : List CellEndpoint := screenA121100Rows02048_03072++screenA121100Rows03072_04096
theorem screenA121100Block02048_04096 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02048 screenA121100Boundary04096 screenA121100Rows02048_04096 :=
  screenA121100Block02048_03072.append screenA121100Block03072_04096

def screenA121100Rows00000_04096 : List CellEndpoint := screenA121100Rows00000_02048++screenA121100Rows02048_04096
theorem screenA121100Block00000_04096 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00000 screenA121100Boundary04096 screenA121100Rows00000_04096 :=
  screenA121100Block00000_02048.append screenA121100Block02048_04096

def screenA121100Rows04096_05120 : List CellEndpoint := screenA121100Rows04096_04608++screenA121100Rows04608_05120
theorem screenA121100Block04096_05120 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04096 screenA121100Boundary05120 screenA121100Rows04096_05120 :=
  screenA121100Block04096_04608.append screenA121100Block04608_05120

def screenA121100Rows05120_06144 : List CellEndpoint := screenA121100Rows05120_05632++screenA121100Rows05632_06144
theorem screenA121100Block05120_06144 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05120 screenA121100Boundary06144 screenA121100Rows05120_06144 :=
  screenA121100Block05120_05632.append screenA121100Block05632_06144

def screenA121100Rows04096_06144 : List CellEndpoint := screenA121100Rows04096_05120++screenA121100Rows05120_06144
theorem screenA121100Block04096_06144 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04096 screenA121100Boundary06144 screenA121100Rows04096_06144 :=
  screenA121100Block04096_05120.append screenA121100Block05120_06144

def screenA121100Rows06144_07168 : List CellEndpoint := screenA121100Rows06144_06656++screenA121100Rows06656_07168
theorem screenA121100Block06144_07168 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06144 screenA121100Boundary07168 screenA121100Rows06144_07168 :=
  screenA121100Block06144_06656.append screenA121100Block06656_07168

def screenA121100Rows07168_08192 : List CellEndpoint := screenA121100Rows07168_07680++screenA121100Rows07680_08192
theorem screenA121100Block07168_08192 : GridCertificateBlock screenA121100Parameters screenA121100Boundary07168 screenA121100Boundary08192 screenA121100Rows07168_08192 :=
  screenA121100Block07168_07680.append screenA121100Block07680_08192

def screenA121100Rows06144_08192 : List CellEndpoint := screenA121100Rows06144_07168++screenA121100Rows07168_08192
theorem screenA121100Block06144_08192 : GridCertificateBlock screenA121100Parameters screenA121100Boundary06144 screenA121100Boundary08192 screenA121100Rows06144_08192 :=
  screenA121100Block06144_07168.append screenA121100Block07168_08192

def screenA121100Rows04096_08192 : List CellEndpoint := screenA121100Rows04096_06144++screenA121100Rows06144_08192
theorem screenA121100Block04096_08192 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04096 screenA121100Boundary08192 screenA121100Rows04096_08192 :=
  screenA121100Block04096_06144.append screenA121100Block06144_08192

def screenA121100Rows00000_08192 : List CellEndpoint := screenA121100Rows00000_04096++screenA121100Rows04096_08192
theorem screenA121100Block00000_08192 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00000 screenA121100Boundary08192 screenA121100Rows00000_08192 :=
  screenA121100Block00000_04096.append screenA121100Block04096_08192

def screenA121100Rows08192_09216 : List CellEndpoint := screenA121100Rows08192_08704++screenA121100Rows08704_09216
theorem screenA121100Block08192_09216 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08192 screenA121100Boundary09216 screenA121100Rows08192_09216 :=
  screenA121100Block08192_08704.append screenA121100Block08704_09216

def screenA121100Rows09216_10240 : List CellEndpoint := screenA121100Rows09216_09728++screenA121100Rows09728_10240
theorem screenA121100Block09216_10240 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09216 screenA121100Boundary10240 screenA121100Rows09216_10240 :=
  screenA121100Block09216_09728.append screenA121100Block09728_10240

def screenA121100Rows08192_10240 : List CellEndpoint := screenA121100Rows08192_09216++screenA121100Rows09216_10240
theorem screenA121100Block08192_10240 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08192 screenA121100Boundary10240 screenA121100Rows08192_10240 :=
  screenA121100Block08192_09216.append screenA121100Block09216_10240

def screenA121100Rows10240_11264 : List CellEndpoint := screenA121100Rows10240_10752++screenA121100Rows10752_11264
theorem screenA121100Block10240_11264 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10240 screenA121100Boundary11264 screenA121100Rows10240_11264 :=
  screenA121100Block10240_10752.append screenA121100Block10752_11264

def screenA121100Rows11264_12288 : List CellEndpoint := screenA121100Rows11264_11776++screenA121100Rows11776_12288
theorem screenA121100Block11264_12288 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11264 screenA121100Boundary12288 screenA121100Rows11264_12288 :=
  screenA121100Block11264_11776.append screenA121100Block11776_12288

def screenA121100Rows10240_12288 : List CellEndpoint := screenA121100Rows10240_11264++screenA121100Rows11264_12288
theorem screenA121100Block10240_12288 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10240 screenA121100Boundary12288 screenA121100Rows10240_12288 :=
  screenA121100Block10240_11264.append screenA121100Block11264_12288

def screenA121100Rows08192_12288 : List CellEndpoint := screenA121100Rows08192_10240++screenA121100Rows10240_12288
theorem screenA121100Block08192_12288 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08192 screenA121100Boundary12288 screenA121100Rows08192_12288 :=
  screenA121100Block08192_10240.append screenA121100Block10240_12288

def screenA121100Rows12288_13312 : List CellEndpoint := screenA121100Rows12288_12800++screenA121100Rows12800_13312
theorem screenA121100Block12288_13312 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12288 screenA121100Boundary13312 screenA121100Rows12288_13312 :=
  screenA121100Block12288_12800.append screenA121100Block12800_13312

def screenA121100Rows13312_14336 : List CellEndpoint := screenA121100Rows13312_13824++screenA121100Rows13824_14336
theorem screenA121100Block13312_14336 : GridCertificateBlock screenA121100Parameters screenA121100Boundary13312 screenA121100Boundary14336 screenA121100Rows13312_14336 :=
  screenA121100Block13312_13824.append screenA121100Block13824_14336

def screenA121100Rows12288_14336 : List CellEndpoint := screenA121100Rows12288_13312++screenA121100Rows13312_14336
theorem screenA121100Block12288_14336 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12288 screenA121100Boundary14336 screenA121100Rows12288_14336 :=
  screenA121100Block12288_13312.append screenA121100Block13312_14336

def screenA121100Rows14336_15360 : List CellEndpoint := screenA121100Rows14336_14848++screenA121100Rows14848_15360
theorem screenA121100Block14336_15360 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14336 screenA121100Boundary15360 screenA121100Rows14336_15360 :=
  screenA121100Block14336_14848.append screenA121100Block14848_15360

def screenA121100Rows15360_16384 : List CellEndpoint := screenA121100Rows15360_15872++screenA121100Rows15872_16384
theorem screenA121100Block15360_16384 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15360 screenA121100Boundary16384 screenA121100Rows15360_16384 :=
  screenA121100Block15360_15872.append screenA121100Block15872_16384

def screenA121100Rows14336_16384 : List CellEndpoint := screenA121100Rows14336_15360++screenA121100Rows15360_16384
theorem screenA121100Block14336_16384 : GridCertificateBlock screenA121100Parameters screenA121100Boundary14336 screenA121100Boundary16384 screenA121100Rows14336_16384 :=
  screenA121100Block14336_15360.append screenA121100Block15360_16384

def screenA121100Rows12288_16384 : List CellEndpoint := screenA121100Rows12288_14336++screenA121100Rows14336_16384
theorem screenA121100Block12288_16384 : GridCertificateBlock screenA121100Parameters screenA121100Boundary12288 screenA121100Boundary16384 screenA121100Rows12288_16384 :=
  screenA121100Block12288_14336.append screenA121100Block14336_16384

def screenA121100Rows08192_16384 : List CellEndpoint := screenA121100Rows08192_12288++screenA121100Rows12288_16384
theorem screenA121100Block08192_16384 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08192 screenA121100Boundary16384 screenA121100Rows08192_16384 :=
  screenA121100Block08192_12288.append screenA121100Block12288_16384

def screenA121100Rows00000_16384 : List CellEndpoint := screenA121100Rows00000_08192++screenA121100Rows08192_16384
theorem screenA121100Block00000_16384 : GridCertificateBlock screenA121100Parameters screenA121100Boundary00000 screenA121100Boundary16384 screenA121100Rows00000_16384 :=
  screenA121100Block00000_08192.append screenA121100Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenA121100Length : screenA121100Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenA121100Block00000_16384 rfl rfl
theorem screenA121100Cells : checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 0 screenA121100Rows00000_16384 = true :=
  screenA121100Block00000_16384.quantiles
theorem screenA121100Meta : checkEndpointMeta 3610472730546080000 ⟨8000000,8000000⟩ 0 screenA121100Rows00000_16384 = true :=
  screenA121100Block00000_16384.metadata
theorem screenA121100Moments : screenA121100Parameters.cutBounds.Block 91000 23
    (fastRoundedRows 91000 23 0 screenA121100Rows00000_16384) MomentAccumulator.empty
    screenA121100Boundary00000.lowSuffix screenA121100Boundary16384.highPrefix MomentAccumulator.empty :=
  screenA121100Block00000_16384.moments

end V8.RealModel.ScreenGrid
