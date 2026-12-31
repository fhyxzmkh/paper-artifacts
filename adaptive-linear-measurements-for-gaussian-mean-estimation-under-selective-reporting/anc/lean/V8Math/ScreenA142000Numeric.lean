import V8Math.ScreenA142000Data00000
import V8Math.ScreenA142000Data00512
import V8Math.ScreenA142000Data01024
import V8Math.ScreenA142000Data01536
import V8Math.ScreenA142000Data02048
import V8Math.ScreenA142000Data02560
import V8Math.ScreenA142000Data03072
import V8Math.ScreenA142000Data03584
import V8Math.ScreenA142000Data04096
import V8Math.ScreenA142000Data04608
import V8Math.ScreenA142000Data05120
import V8Math.ScreenA142000Data05632
import V8Math.ScreenA142000Data06144
import V8Math.ScreenA142000Data06656
import V8Math.ScreenA142000Data07168
import V8Math.ScreenA142000Data07680
import V8Math.ScreenA142000Data08192
import V8Math.ScreenA142000Data08704
import V8Math.ScreenA142000Data09216
import V8Math.ScreenA142000Data09728
import V8Math.ScreenA142000Data10240
import V8Math.ScreenA142000Data10752
import V8Math.ScreenA142000Data11264
import V8Math.ScreenA142000Data11776
import V8Math.ScreenA142000Data12288
import V8Math.ScreenA142000Data12800
import V8Math.ScreenA142000Data13312
import V8Math.ScreenA142000Data13824
import V8Math.ScreenA142000Data14336
import V8Math.ScreenA142000Data14848
import V8Math.ScreenA142000Data15360
import V8Math.ScreenA142000Data15872

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA142000Rows00000_01024 : List CellEndpoint := screenA142000Rows00000_00512++screenA142000Rows00512_01024
theorem screenA142000Block00000_01024 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00000 screenA142000Boundary01024 screenA142000Rows00000_01024 :=
  screenA142000Block00000_00512.append screenA142000Block00512_01024

def screenA142000Rows01024_02048 : List CellEndpoint := screenA142000Rows01024_01536++screenA142000Rows01536_02048
theorem screenA142000Block01024_02048 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01024 screenA142000Boundary02048 screenA142000Rows01024_02048 :=
  screenA142000Block01024_01536.append screenA142000Block01536_02048

def screenA142000Rows00000_02048 : List CellEndpoint := screenA142000Rows00000_01024++screenA142000Rows01024_02048
theorem screenA142000Block00000_02048 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00000 screenA142000Boundary02048 screenA142000Rows00000_02048 :=
  screenA142000Block00000_01024.append screenA142000Block01024_02048

def screenA142000Rows02048_03072 : List CellEndpoint := screenA142000Rows02048_02560++screenA142000Rows02560_03072
theorem screenA142000Block02048_03072 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02048 screenA142000Boundary03072 screenA142000Rows02048_03072 :=
  screenA142000Block02048_02560.append screenA142000Block02560_03072

def screenA142000Rows03072_04096 : List CellEndpoint := screenA142000Rows03072_03584++screenA142000Rows03584_04096
theorem screenA142000Block03072_04096 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03072 screenA142000Boundary04096 screenA142000Rows03072_04096 :=
  screenA142000Block03072_03584.append screenA142000Block03584_04096

def screenA142000Rows02048_04096 : List CellEndpoint := screenA142000Rows02048_03072++screenA142000Rows03072_04096
theorem screenA142000Block02048_04096 : GridCertificateBlock screenA142000Parameters screenA142000Boundary02048 screenA142000Boundary04096 screenA142000Rows02048_04096 :=
  screenA142000Block02048_03072.append screenA142000Block03072_04096

def screenA142000Rows00000_04096 : List CellEndpoint := screenA142000Rows00000_02048++screenA142000Rows02048_04096
theorem screenA142000Block00000_04096 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00000 screenA142000Boundary04096 screenA142000Rows00000_04096 :=
  screenA142000Block00000_02048.append screenA142000Block02048_04096

def screenA142000Rows04096_05120 : List CellEndpoint := screenA142000Rows04096_04608++screenA142000Rows04608_05120
theorem screenA142000Block04096_05120 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04096 screenA142000Boundary05120 screenA142000Rows04096_05120 :=
  screenA142000Block04096_04608.append screenA142000Block04608_05120

def screenA142000Rows05120_06144 : List CellEndpoint := screenA142000Rows05120_05632++screenA142000Rows05632_06144
theorem screenA142000Block05120_06144 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05120 screenA142000Boundary06144 screenA142000Rows05120_06144 :=
  screenA142000Block05120_05632.append screenA142000Block05632_06144

def screenA142000Rows04096_06144 : List CellEndpoint := screenA142000Rows04096_05120++screenA142000Rows05120_06144
theorem screenA142000Block04096_06144 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04096 screenA142000Boundary06144 screenA142000Rows04096_06144 :=
  screenA142000Block04096_05120.append screenA142000Block05120_06144

def screenA142000Rows06144_07168 : List CellEndpoint := screenA142000Rows06144_06656++screenA142000Rows06656_07168
theorem screenA142000Block06144_07168 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06144 screenA142000Boundary07168 screenA142000Rows06144_07168 :=
  screenA142000Block06144_06656.append screenA142000Block06656_07168

def screenA142000Rows07168_08192 : List CellEndpoint := screenA142000Rows07168_07680++screenA142000Rows07680_08192
theorem screenA142000Block07168_08192 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07168 screenA142000Boundary08192 screenA142000Rows07168_08192 :=
  screenA142000Block07168_07680.append screenA142000Block07680_08192

def screenA142000Rows06144_08192 : List CellEndpoint := screenA142000Rows06144_07168++screenA142000Rows07168_08192
theorem screenA142000Block06144_08192 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06144 screenA142000Boundary08192 screenA142000Rows06144_08192 :=
  screenA142000Block06144_07168.append screenA142000Block07168_08192

def screenA142000Rows04096_08192 : List CellEndpoint := screenA142000Rows04096_06144++screenA142000Rows06144_08192
theorem screenA142000Block04096_08192 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04096 screenA142000Boundary08192 screenA142000Rows04096_08192 :=
  screenA142000Block04096_06144.append screenA142000Block06144_08192

def screenA142000Rows00000_08192 : List CellEndpoint := screenA142000Rows00000_04096++screenA142000Rows04096_08192
theorem screenA142000Block00000_08192 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00000 screenA142000Boundary08192 screenA142000Rows00000_08192 :=
  screenA142000Block00000_04096.append screenA142000Block04096_08192

def screenA142000Rows08192_09216 : List CellEndpoint := screenA142000Rows08192_08704++screenA142000Rows08704_09216
theorem screenA142000Block08192_09216 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08192 screenA142000Boundary09216 screenA142000Rows08192_09216 :=
  screenA142000Block08192_08704.append screenA142000Block08704_09216

def screenA142000Rows09216_10240 : List CellEndpoint := screenA142000Rows09216_09728++screenA142000Rows09728_10240
theorem screenA142000Block09216_10240 : GridCertificateBlock screenA142000Parameters screenA142000Boundary09216 screenA142000Boundary10240 screenA142000Rows09216_10240 :=
  screenA142000Block09216_09728.append screenA142000Block09728_10240

def screenA142000Rows08192_10240 : List CellEndpoint := screenA142000Rows08192_09216++screenA142000Rows09216_10240
theorem screenA142000Block08192_10240 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08192 screenA142000Boundary10240 screenA142000Rows08192_10240 :=
  screenA142000Block08192_09216.append screenA142000Block09216_10240

def screenA142000Rows10240_11264 : List CellEndpoint := screenA142000Rows10240_10752++screenA142000Rows10752_11264
theorem screenA142000Block10240_11264 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10240 screenA142000Boundary11264 screenA142000Rows10240_11264 :=
  screenA142000Block10240_10752.append screenA142000Block10752_11264

def screenA142000Rows11264_12288 : List CellEndpoint := screenA142000Rows11264_11776++screenA142000Rows11776_12288
theorem screenA142000Block11264_12288 : GridCertificateBlock screenA142000Parameters screenA142000Boundary11264 screenA142000Boundary12288 screenA142000Rows11264_12288 :=
  screenA142000Block11264_11776.append screenA142000Block11776_12288

def screenA142000Rows10240_12288 : List CellEndpoint := screenA142000Rows10240_11264++screenA142000Rows11264_12288
theorem screenA142000Block10240_12288 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10240 screenA142000Boundary12288 screenA142000Rows10240_12288 :=
  screenA142000Block10240_11264.append screenA142000Block11264_12288

def screenA142000Rows08192_12288 : List CellEndpoint := screenA142000Rows08192_10240++screenA142000Rows10240_12288
theorem screenA142000Block08192_12288 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08192 screenA142000Boundary12288 screenA142000Rows08192_12288 :=
  screenA142000Block08192_10240.append screenA142000Block10240_12288

def screenA142000Rows12288_13312 : List CellEndpoint := screenA142000Rows12288_12800++screenA142000Rows12800_13312
theorem screenA142000Block12288_13312 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12288 screenA142000Boundary13312 screenA142000Rows12288_13312 :=
  screenA142000Block12288_12800.append screenA142000Block12800_13312

def screenA142000Rows13312_14336 : List CellEndpoint := screenA142000Rows13312_13824++screenA142000Rows13824_14336
theorem screenA142000Block13312_14336 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13312 screenA142000Boundary14336 screenA142000Rows13312_14336 :=
  screenA142000Block13312_13824.append screenA142000Block13824_14336

def screenA142000Rows12288_14336 : List CellEndpoint := screenA142000Rows12288_13312++screenA142000Rows13312_14336
theorem screenA142000Block12288_14336 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12288 screenA142000Boundary14336 screenA142000Rows12288_14336 :=
  screenA142000Block12288_13312.append screenA142000Block13312_14336

def screenA142000Rows14336_15360 : List CellEndpoint := screenA142000Rows14336_14848++screenA142000Rows14848_15360
theorem screenA142000Block14336_15360 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14336 screenA142000Boundary15360 screenA142000Rows14336_15360 :=
  screenA142000Block14336_14848.append screenA142000Block14848_15360

def screenA142000Rows15360_16384 : List CellEndpoint := screenA142000Rows15360_15872++screenA142000Rows15872_16384
theorem screenA142000Block15360_16384 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15360 screenA142000Boundary16384 screenA142000Rows15360_16384 :=
  screenA142000Block15360_15872.append screenA142000Block15872_16384

def screenA142000Rows14336_16384 : List CellEndpoint := screenA142000Rows14336_15360++screenA142000Rows15360_16384
theorem screenA142000Block14336_16384 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14336 screenA142000Boundary16384 screenA142000Rows14336_16384 :=
  screenA142000Block14336_15360.append screenA142000Block15360_16384

def screenA142000Rows12288_16384 : List CellEndpoint := screenA142000Rows12288_14336++screenA142000Rows14336_16384
theorem screenA142000Block12288_16384 : GridCertificateBlock screenA142000Parameters screenA142000Boundary12288 screenA142000Boundary16384 screenA142000Rows12288_16384 :=
  screenA142000Block12288_14336.append screenA142000Block14336_16384

def screenA142000Rows08192_16384 : List CellEndpoint := screenA142000Rows08192_12288++screenA142000Rows12288_16384
theorem screenA142000Block08192_16384 : GridCertificateBlock screenA142000Parameters screenA142000Boundary08192 screenA142000Boundary16384 screenA142000Rows08192_16384 :=
  screenA142000Block08192_12288.append screenA142000Block12288_16384

def screenA142000Rows00000_16384 : List CellEndpoint := screenA142000Rows00000_08192++screenA142000Rows08192_16384
theorem screenA142000Block00000_16384 : GridCertificateBlock screenA142000Parameters screenA142000Boundary00000 screenA142000Boundary16384 screenA142000Rows00000_16384 :=
  screenA142000Block00000_08192.append screenA142000Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenA142000Length : screenA142000Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenA142000Block00000_16384 rfl rfl
theorem screenA142000Cells : checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 0 screenA142000Rows00000_16384 = true :=
  screenA142000Block00000_16384.quantiles
theorem screenA142000Meta : checkEndpointMeta 3526833347632980000 ⟨8000000,8000000⟩ 0 screenA142000Rows00000_16384 = true :=
  screenA142000Block00000_16384.metadata
theorem screenA142000Moments : screenA142000Parameters.cutBounds.Block 107000 23
    (fastRoundedRows 107000 23 0 screenA142000Rows00000_16384) MomentAccumulator.empty
    screenA142000Boundary00000.lowSuffix screenA142000Boundary16384.highPrefix MomentAccumulator.empty :=
  screenA142000Block00000_16384.moments

end V8.RealModel.ScreenGrid
