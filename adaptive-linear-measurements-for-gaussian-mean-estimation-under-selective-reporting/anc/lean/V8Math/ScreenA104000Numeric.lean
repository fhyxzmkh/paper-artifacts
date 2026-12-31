import V8Math.ScreenA104000Data00000
import V8Math.ScreenA104000Data00512
import V8Math.ScreenA104000Data01024
import V8Math.ScreenA104000Data01536
import V8Math.ScreenA104000Data02048
import V8Math.ScreenA104000Data02560
import V8Math.ScreenA104000Data03072
import V8Math.ScreenA104000Data03584
import V8Math.ScreenA104000Data04096
import V8Math.ScreenA104000Data04608
import V8Math.ScreenA104000Data05120
import V8Math.ScreenA104000Data05632
import V8Math.ScreenA104000Data06144
import V8Math.ScreenA104000Data06656
import V8Math.ScreenA104000Data07168
import V8Math.ScreenA104000Data07680
import V8Math.ScreenA104000Data08192
import V8Math.ScreenA104000Data08704
import V8Math.ScreenA104000Data09216
import V8Math.ScreenA104000Data09728
import V8Math.ScreenA104000Data10240
import V8Math.ScreenA104000Data10752
import V8Math.ScreenA104000Data11264
import V8Math.ScreenA104000Data11776
import V8Math.ScreenA104000Data12288
import V8Math.ScreenA104000Data12800
import V8Math.ScreenA104000Data13312
import V8Math.ScreenA104000Data13824
import V8Math.ScreenA104000Data14336
import V8Math.ScreenA104000Data14848
import V8Math.ScreenA104000Data15360
import V8Math.ScreenA104000Data15872

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA104000Rows00000_01024 : List CellEndpoint := screenA104000Rows00000_00512++screenA104000Rows00512_01024
theorem screenA104000Block00000_01024 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00000 screenA104000Boundary01024 screenA104000Rows00000_01024 :=
  screenA104000Block00000_00512.append screenA104000Block00512_01024

def screenA104000Rows01024_02048 : List CellEndpoint := screenA104000Rows01024_01536++screenA104000Rows01536_02048
theorem screenA104000Block01024_02048 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01024 screenA104000Boundary02048 screenA104000Rows01024_02048 :=
  screenA104000Block01024_01536.append screenA104000Block01536_02048

def screenA104000Rows00000_02048 : List CellEndpoint := screenA104000Rows00000_01024++screenA104000Rows01024_02048
theorem screenA104000Block00000_02048 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00000 screenA104000Boundary02048 screenA104000Rows00000_02048 :=
  screenA104000Block00000_01024.append screenA104000Block01024_02048

def screenA104000Rows02048_03072 : List CellEndpoint := screenA104000Rows02048_02560++screenA104000Rows02560_03072
theorem screenA104000Block02048_03072 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02048 screenA104000Boundary03072 screenA104000Rows02048_03072 :=
  screenA104000Block02048_02560.append screenA104000Block02560_03072

def screenA104000Rows03072_04096 : List CellEndpoint := screenA104000Rows03072_03584++screenA104000Rows03584_04096
theorem screenA104000Block03072_04096 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03072 screenA104000Boundary04096 screenA104000Rows03072_04096 :=
  screenA104000Block03072_03584.append screenA104000Block03584_04096

def screenA104000Rows02048_04096 : List CellEndpoint := screenA104000Rows02048_03072++screenA104000Rows03072_04096
theorem screenA104000Block02048_04096 : GridCertificateBlock screenA104000Parameters screenA104000Boundary02048 screenA104000Boundary04096 screenA104000Rows02048_04096 :=
  screenA104000Block02048_03072.append screenA104000Block03072_04096

def screenA104000Rows00000_04096 : List CellEndpoint := screenA104000Rows00000_02048++screenA104000Rows02048_04096
theorem screenA104000Block00000_04096 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00000 screenA104000Boundary04096 screenA104000Rows00000_04096 :=
  screenA104000Block00000_02048.append screenA104000Block02048_04096

def screenA104000Rows04096_05120 : List CellEndpoint := screenA104000Rows04096_04608++screenA104000Rows04608_05120
theorem screenA104000Block04096_05120 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04096 screenA104000Boundary05120 screenA104000Rows04096_05120 :=
  screenA104000Block04096_04608.append screenA104000Block04608_05120

def screenA104000Rows05120_06144 : List CellEndpoint := screenA104000Rows05120_05632++screenA104000Rows05632_06144
theorem screenA104000Block05120_06144 : GridCertificateBlock screenA104000Parameters screenA104000Boundary05120 screenA104000Boundary06144 screenA104000Rows05120_06144 :=
  screenA104000Block05120_05632.append screenA104000Block05632_06144

def screenA104000Rows04096_06144 : List CellEndpoint := screenA104000Rows04096_05120++screenA104000Rows05120_06144
theorem screenA104000Block04096_06144 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04096 screenA104000Boundary06144 screenA104000Rows04096_06144 :=
  screenA104000Block04096_05120.append screenA104000Block05120_06144

def screenA104000Rows06144_07168 : List CellEndpoint := screenA104000Rows06144_06656++screenA104000Rows06656_07168
theorem screenA104000Block06144_07168 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06144 screenA104000Boundary07168 screenA104000Rows06144_07168 :=
  screenA104000Block06144_06656.append screenA104000Block06656_07168

def screenA104000Rows07168_08192 : List CellEndpoint := screenA104000Rows07168_07680++screenA104000Rows07680_08192
theorem screenA104000Block07168_08192 : GridCertificateBlock screenA104000Parameters screenA104000Boundary07168 screenA104000Boundary08192 screenA104000Rows07168_08192 :=
  screenA104000Block07168_07680.append screenA104000Block07680_08192

def screenA104000Rows06144_08192 : List CellEndpoint := screenA104000Rows06144_07168++screenA104000Rows07168_08192
theorem screenA104000Block06144_08192 : GridCertificateBlock screenA104000Parameters screenA104000Boundary06144 screenA104000Boundary08192 screenA104000Rows06144_08192 :=
  screenA104000Block06144_07168.append screenA104000Block07168_08192

def screenA104000Rows04096_08192 : List CellEndpoint := screenA104000Rows04096_06144++screenA104000Rows06144_08192
theorem screenA104000Block04096_08192 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04096 screenA104000Boundary08192 screenA104000Rows04096_08192 :=
  screenA104000Block04096_06144.append screenA104000Block06144_08192

def screenA104000Rows00000_08192 : List CellEndpoint := screenA104000Rows00000_04096++screenA104000Rows04096_08192
theorem screenA104000Block00000_08192 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00000 screenA104000Boundary08192 screenA104000Rows00000_08192 :=
  screenA104000Block00000_04096.append screenA104000Block04096_08192

def screenA104000Rows08192_09216 : List CellEndpoint := screenA104000Rows08192_08704++screenA104000Rows08704_09216
theorem screenA104000Block08192_09216 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08192 screenA104000Boundary09216 screenA104000Rows08192_09216 :=
  screenA104000Block08192_08704.append screenA104000Block08704_09216

def screenA104000Rows09216_10240 : List CellEndpoint := screenA104000Rows09216_09728++screenA104000Rows09728_10240
theorem screenA104000Block09216_10240 : GridCertificateBlock screenA104000Parameters screenA104000Boundary09216 screenA104000Boundary10240 screenA104000Rows09216_10240 :=
  screenA104000Block09216_09728.append screenA104000Block09728_10240

def screenA104000Rows08192_10240 : List CellEndpoint := screenA104000Rows08192_09216++screenA104000Rows09216_10240
theorem screenA104000Block08192_10240 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08192 screenA104000Boundary10240 screenA104000Rows08192_10240 :=
  screenA104000Block08192_09216.append screenA104000Block09216_10240

def screenA104000Rows10240_11264 : List CellEndpoint := screenA104000Rows10240_10752++screenA104000Rows10752_11264
theorem screenA104000Block10240_11264 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10240 screenA104000Boundary11264 screenA104000Rows10240_11264 :=
  screenA104000Block10240_10752.append screenA104000Block10752_11264

def screenA104000Rows11264_12288 : List CellEndpoint := screenA104000Rows11264_11776++screenA104000Rows11776_12288
theorem screenA104000Block11264_12288 : GridCertificateBlock screenA104000Parameters screenA104000Boundary11264 screenA104000Boundary12288 screenA104000Rows11264_12288 :=
  screenA104000Block11264_11776.append screenA104000Block11776_12288

def screenA104000Rows10240_12288 : List CellEndpoint := screenA104000Rows10240_11264++screenA104000Rows11264_12288
theorem screenA104000Block10240_12288 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10240 screenA104000Boundary12288 screenA104000Rows10240_12288 :=
  screenA104000Block10240_11264.append screenA104000Block11264_12288

def screenA104000Rows08192_12288 : List CellEndpoint := screenA104000Rows08192_10240++screenA104000Rows10240_12288
theorem screenA104000Block08192_12288 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08192 screenA104000Boundary12288 screenA104000Rows08192_12288 :=
  screenA104000Block08192_10240.append screenA104000Block10240_12288

def screenA104000Rows12288_13312 : List CellEndpoint := screenA104000Rows12288_12800++screenA104000Rows12800_13312
theorem screenA104000Block12288_13312 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12288 screenA104000Boundary13312 screenA104000Rows12288_13312 :=
  screenA104000Block12288_12800.append screenA104000Block12800_13312

def screenA104000Rows13312_14336 : List CellEndpoint := screenA104000Rows13312_13824++screenA104000Rows13824_14336
theorem screenA104000Block13312_14336 : GridCertificateBlock screenA104000Parameters screenA104000Boundary13312 screenA104000Boundary14336 screenA104000Rows13312_14336 :=
  screenA104000Block13312_13824.append screenA104000Block13824_14336

def screenA104000Rows12288_14336 : List CellEndpoint := screenA104000Rows12288_13312++screenA104000Rows13312_14336
theorem screenA104000Block12288_14336 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12288 screenA104000Boundary14336 screenA104000Rows12288_14336 :=
  screenA104000Block12288_13312.append screenA104000Block13312_14336

def screenA104000Rows14336_15360 : List CellEndpoint := screenA104000Rows14336_14848++screenA104000Rows14848_15360
theorem screenA104000Block14336_15360 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14336 screenA104000Boundary15360 screenA104000Rows14336_15360 :=
  screenA104000Block14336_14848.append screenA104000Block14848_15360

def screenA104000Rows15360_16384 : List CellEndpoint := screenA104000Rows15360_15872++screenA104000Rows15872_16384
theorem screenA104000Block15360_16384 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15360 screenA104000Boundary16384 screenA104000Rows15360_16384 :=
  screenA104000Block15360_15872.append screenA104000Block15872_16384

def screenA104000Rows14336_16384 : List CellEndpoint := screenA104000Rows14336_15360++screenA104000Rows15360_16384
theorem screenA104000Block14336_16384 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14336 screenA104000Boundary16384 screenA104000Rows14336_16384 :=
  screenA104000Block14336_15360.append screenA104000Block15360_16384

def screenA104000Rows12288_16384 : List CellEndpoint := screenA104000Rows12288_14336++screenA104000Rows14336_16384
theorem screenA104000Block12288_16384 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12288 screenA104000Boundary16384 screenA104000Rows12288_16384 :=
  screenA104000Block12288_14336.append screenA104000Block14336_16384

def screenA104000Rows08192_16384 : List CellEndpoint := screenA104000Rows08192_12288++screenA104000Rows12288_16384
theorem screenA104000Block08192_16384 : GridCertificateBlock screenA104000Parameters screenA104000Boundary08192 screenA104000Boundary16384 screenA104000Rows08192_16384 :=
  screenA104000Block08192_12288.append screenA104000Block12288_16384

def screenA104000Rows00000_16384 : List CellEndpoint := screenA104000Rows00000_08192++screenA104000Rows08192_16384
theorem screenA104000Block00000_16384 : GridCertificateBlock screenA104000Parameters screenA104000Boundary00000 screenA104000Boundary16384 screenA104000Rows00000_16384 :=
  screenA104000Block00000_08192.append screenA104000Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenA104000Length : screenA104000Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenA104000Block00000_16384 rfl rfl
theorem screenA104000Cells : checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 0 screenA104000Rows00000_16384 = true :=
  screenA104000Block00000_16384.quantiles
theorem screenA104000Meta : checkEndpointMeta 3658036590148780000 ⟨8000000,8000000⟩ 0 screenA104000Rows00000_16384 = true :=
  screenA104000Block00000_16384.metadata
theorem screenA104000Moments : screenA104000Parameters.cutBounds.Block 77000 23
    (fastRoundedRows 77000 23 0 screenA104000Rows00000_16384) MomentAccumulator.empty
    screenA104000Boundary00000.lowSuffix screenA104000Boundary16384.highPrefix MomentAccumulator.empty :=
  screenA104000Block00000_16384.moments

end V8.RealModel.ScreenGrid
