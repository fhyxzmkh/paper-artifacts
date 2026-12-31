import V8Math.ScreenA185700Data00000
import V8Math.ScreenA185700Data00512
import V8Math.ScreenA185700Data01024
import V8Math.ScreenA185700Data01536
import V8Math.ScreenA185700Data02048
import V8Math.ScreenA185700Data02560
import V8Math.ScreenA185700Data03072
import V8Math.ScreenA185700Data03584
import V8Math.ScreenA185700Data04096
import V8Math.ScreenA185700Data04608
import V8Math.ScreenA185700Data05120
import V8Math.ScreenA185700Data05632
import V8Math.ScreenA185700Data06144
import V8Math.ScreenA185700Data06656
import V8Math.ScreenA185700Data07168
import V8Math.ScreenA185700Data07680
import V8Math.ScreenA185700Data08192
import V8Math.ScreenA185700Data08704
import V8Math.ScreenA185700Data09216
import V8Math.ScreenA185700Data09728
import V8Math.ScreenA185700Data10240
import V8Math.ScreenA185700Data10752
import V8Math.ScreenA185700Data11264
import V8Math.ScreenA185700Data11776
import V8Math.ScreenA185700Data12288
import V8Math.ScreenA185700Data12800
import V8Math.ScreenA185700Data13312
import V8Math.ScreenA185700Data13824
import V8Math.ScreenA185700Data14336
import V8Math.ScreenA185700Data14848
import V8Math.ScreenA185700Data15360
import V8Math.ScreenA185700Data15872

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA185700Rows00000_01024 : List CellEndpoint := screenA185700Rows00000_00512++screenA185700Rows00512_01024
theorem screenA185700Block00000_01024 : GridCertificateBlock screenA185700Parameters screenA185700Boundary00000 screenA185700Boundary01024 screenA185700Rows00000_01024 :=
  screenA185700Block00000_00512.append screenA185700Block00512_01024

def screenA185700Rows01024_02048 : List CellEndpoint := screenA185700Rows01024_01536++screenA185700Rows01536_02048
theorem screenA185700Block01024_02048 : GridCertificateBlock screenA185700Parameters screenA185700Boundary01024 screenA185700Boundary02048 screenA185700Rows01024_02048 :=
  screenA185700Block01024_01536.append screenA185700Block01536_02048

def screenA185700Rows00000_02048 : List CellEndpoint := screenA185700Rows00000_01024++screenA185700Rows01024_02048
theorem screenA185700Block00000_02048 : GridCertificateBlock screenA185700Parameters screenA185700Boundary00000 screenA185700Boundary02048 screenA185700Rows00000_02048 :=
  screenA185700Block00000_01024.append screenA185700Block01024_02048

def screenA185700Rows02048_03072 : List CellEndpoint := screenA185700Rows02048_02560++screenA185700Rows02560_03072
theorem screenA185700Block02048_03072 : GridCertificateBlock screenA185700Parameters screenA185700Boundary02048 screenA185700Boundary03072 screenA185700Rows02048_03072 :=
  screenA185700Block02048_02560.append screenA185700Block02560_03072

def screenA185700Rows03072_04096 : List CellEndpoint := screenA185700Rows03072_03584++screenA185700Rows03584_04096
theorem screenA185700Block03072_04096 : GridCertificateBlock screenA185700Parameters screenA185700Boundary03072 screenA185700Boundary04096 screenA185700Rows03072_04096 :=
  screenA185700Block03072_03584.append screenA185700Block03584_04096

def screenA185700Rows02048_04096 : List CellEndpoint := screenA185700Rows02048_03072++screenA185700Rows03072_04096
theorem screenA185700Block02048_04096 : GridCertificateBlock screenA185700Parameters screenA185700Boundary02048 screenA185700Boundary04096 screenA185700Rows02048_04096 :=
  screenA185700Block02048_03072.append screenA185700Block03072_04096

def screenA185700Rows00000_04096 : List CellEndpoint := screenA185700Rows00000_02048++screenA185700Rows02048_04096
theorem screenA185700Block00000_04096 : GridCertificateBlock screenA185700Parameters screenA185700Boundary00000 screenA185700Boundary04096 screenA185700Rows00000_04096 :=
  screenA185700Block00000_02048.append screenA185700Block02048_04096

def screenA185700Rows04096_05120 : List CellEndpoint := screenA185700Rows04096_04608++screenA185700Rows04608_05120
theorem screenA185700Block04096_05120 : GridCertificateBlock screenA185700Parameters screenA185700Boundary04096 screenA185700Boundary05120 screenA185700Rows04096_05120 :=
  screenA185700Block04096_04608.append screenA185700Block04608_05120

def screenA185700Rows05120_06144 : List CellEndpoint := screenA185700Rows05120_05632++screenA185700Rows05632_06144
theorem screenA185700Block05120_06144 : GridCertificateBlock screenA185700Parameters screenA185700Boundary05120 screenA185700Boundary06144 screenA185700Rows05120_06144 :=
  screenA185700Block05120_05632.append screenA185700Block05632_06144

def screenA185700Rows04096_06144 : List CellEndpoint := screenA185700Rows04096_05120++screenA185700Rows05120_06144
theorem screenA185700Block04096_06144 : GridCertificateBlock screenA185700Parameters screenA185700Boundary04096 screenA185700Boundary06144 screenA185700Rows04096_06144 :=
  screenA185700Block04096_05120.append screenA185700Block05120_06144

def screenA185700Rows06144_07168 : List CellEndpoint := screenA185700Rows06144_06656++screenA185700Rows06656_07168
theorem screenA185700Block06144_07168 : GridCertificateBlock screenA185700Parameters screenA185700Boundary06144 screenA185700Boundary07168 screenA185700Rows06144_07168 :=
  screenA185700Block06144_06656.append screenA185700Block06656_07168

def screenA185700Rows07168_08192 : List CellEndpoint := screenA185700Rows07168_07680++screenA185700Rows07680_08192
theorem screenA185700Block07168_08192 : GridCertificateBlock screenA185700Parameters screenA185700Boundary07168 screenA185700Boundary08192 screenA185700Rows07168_08192 :=
  screenA185700Block07168_07680.append screenA185700Block07680_08192

def screenA185700Rows06144_08192 : List CellEndpoint := screenA185700Rows06144_07168++screenA185700Rows07168_08192
theorem screenA185700Block06144_08192 : GridCertificateBlock screenA185700Parameters screenA185700Boundary06144 screenA185700Boundary08192 screenA185700Rows06144_08192 :=
  screenA185700Block06144_07168.append screenA185700Block07168_08192

def screenA185700Rows04096_08192 : List CellEndpoint := screenA185700Rows04096_06144++screenA185700Rows06144_08192
theorem screenA185700Block04096_08192 : GridCertificateBlock screenA185700Parameters screenA185700Boundary04096 screenA185700Boundary08192 screenA185700Rows04096_08192 :=
  screenA185700Block04096_06144.append screenA185700Block06144_08192

def screenA185700Rows00000_08192 : List CellEndpoint := screenA185700Rows00000_04096++screenA185700Rows04096_08192
theorem screenA185700Block00000_08192 : GridCertificateBlock screenA185700Parameters screenA185700Boundary00000 screenA185700Boundary08192 screenA185700Rows00000_08192 :=
  screenA185700Block00000_04096.append screenA185700Block04096_08192

def screenA185700Rows08192_09216 : List CellEndpoint := screenA185700Rows08192_08704++screenA185700Rows08704_09216
theorem screenA185700Block08192_09216 : GridCertificateBlock screenA185700Parameters screenA185700Boundary08192 screenA185700Boundary09216 screenA185700Rows08192_09216 :=
  screenA185700Block08192_08704.append screenA185700Block08704_09216

def screenA185700Rows09216_10240 : List CellEndpoint := screenA185700Rows09216_09728++screenA185700Rows09728_10240
theorem screenA185700Block09216_10240 : GridCertificateBlock screenA185700Parameters screenA185700Boundary09216 screenA185700Boundary10240 screenA185700Rows09216_10240 :=
  screenA185700Block09216_09728.append screenA185700Block09728_10240

def screenA185700Rows08192_10240 : List CellEndpoint := screenA185700Rows08192_09216++screenA185700Rows09216_10240
theorem screenA185700Block08192_10240 : GridCertificateBlock screenA185700Parameters screenA185700Boundary08192 screenA185700Boundary10240 screenA185700Rows08192_10240 :=
  screenA185700Block08192_09216.append screenA185700Block09216_10240

def screenA185700Rows10240_11264 : List CellEndpoint := screenA185700Rows10240_10752++screenA185700Rows10752_11264
theorem screenA185700Block10240_11264 : GridCertificateBlock screenA185700Parameters screenA185700Boundary10240 screenA185700Boundary11264 screenA185700Rows10240_11264 :=
  screenA185700Block10240_10752.append screenA185700Block10752_11264

def screenA185700Rows11264_12288 : List CellEndpoint := screenA185700Rows11264_11776++screenA185700Rows11776_12288
theorem screenA185700Block11264_12288 : GridCertificateBlock screenA185700Parameters screenA185700Boundary11264 screenA185700Boundary12288 screenA185700Rows11264_12288 :=
  screenA185700Block11264_11776.append screenA185700Block11776_12288

def screenA185700Rows10240_12288 : List CellEndpoint := screenA185700Rows10240_11264++screenA185700Rows11264_12288
theorem screenA185700Block10240_12288 : GridCertificateBlock screenA185700Parameters screenA185700Boundary10240 screenA185700Boundary12288 screenA185700Rows10240_12288 :=
  screenA185700Block10240_11264.append screenA185700Block11264_12288

def screenA185700Rows08192_12288 : List CellEndpoint := screenA185700Rows08192_10240++screenA185700Rows10240_12288
theorem screenA185700Block08192_12288 : GridCertificateBlock screenA185700Parameters screenA185700Boundary08192 screenA185700Boundary12288 screenA185700Rows08192_12288 :=
  screenA185700Block08192_10240.append screenA185700Block10240_12288

def screenA185700Rows12288_13312 : List CellEndpoint := screenA185700Rows12288_12800++screenA185700Rows12800_13312
theorem screenA185700Block12288_13312 : GridCertificateBlock screenA185700Parameters screenA185700Boundary12288 screenA185700Boundary13312 screenA185700Rows12288_13312 :=
  screenA185700Block12288_12800.append screenA185700Block12800_13312

def screenA185700Rows13312_14336 : List CellEndpoint := screenA185700Rows13312_13824++screenA185700Rows13824_14336
theorem screenA185700Block13312_14336 : GridCertificateBlock screenA185700Parameters screenA185700Boundary13312 screenA185700Boundary14336 screenA185700Rows13312_14336 :=
  screenA185700Block13312_13824.append screenA185700Block13824_14336

def screenA185700Rows12288_14336 : List CellEndpoint := screenA185700Rows12288_13312++screenA185700Rows13312_14336
theorem screenA185700Block12288_14336 : GridCertificateBlock screenA185700Parameters screenA185700Boundary12288 screenA185700Boundary14336 screenA185700Rows12288_14336 :=
  screenA185700Block12288_13312.append screenA185700Block13312_14336

def screenA185700Rows14336_15360 : List CellEndpoint := screenA185700Rows14336_14848++screenA185700Rows14848_15360
theorem screenA185700Block14336_15360 : GridCertificateBlock screenA185700Parameters screenA185700Boundary14336 screenA185700Boundary15360 screenA185700Rows14336_15360 :=
  screenA185700Block14336_14848.append screenA185700Block14848_15360

def screenA185700Rows15360_16384 : List CellEndpoint := screenA185700Rows15360_15872++screenA185700Rows15872_16384
theorem screenA185700Block15360_16384 : GridCertificateBlock screenA185700Parameters screenA185700Boundary15360 screenA185700Boundary16384 screenA185700Rows15360_16384 :=
  screenA185700Block15360_15872.append screenA185700Block15872_16384

def screenA185700Rows14336_16384 : List CellEndpoint := screenA185700Rows14336_15360++screenA185700Rows15360_16384
theorem screenA185700Block14336_16384 : GridCertificateBlock screenA185700Parameters screenA185700Boundary14336 screenA185700Boundary16384 screenA185700Rows14336_16384 :=
  screenA185700Block14336_15360.append screenA185700Block15360_16384

def screenA185700Rows12288_16384 : List CellEndpoint := screenA185700Rows12288_14336++screenA185700Rows14336_16384
theorem screenA185700Block12288_16384 : GridCertificateBlock screenA185700Parameters screenA185700Boundary12288 screenA185700Boundary16384 screenA185700Rows12288_16384 :=
  screenA185700Block12288_14336.append screenA185700Block14336_16384

def screenA185700Rows08192_16384 : List CellEndpoint := screenA185700Rows08192_12288++screenA185700Rows12288_16384
theorem screenA185700Block08192_16384 : GridCertificateBlock screenA185700Parameters screenA185700Boundary08192 screenA185700Boundary16384 screenA185700Rows08192_16384 :=
  screenA185700Block08192_12288.append screenA185700Block12288_16384

def screenA185700Rows00000_16384 : List CellEndpoint := screenA185700Rows00000_08192++screenA185700Rows08192_16384
theorem screenA185700Block00000_16384 : GridCertificateBlock screenA185700Parameters screenA185700Boundary00000 screenA185700Boundary16384 screenA185700Rows00000_16384 :=
  screenA185700Block00000_08192.append screenA185700Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenA185700Length : screenA185700Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenA185700Block00000_16384 rfl rfl
theorem screenA185700Cells : checkCells (inflateTail directSmallTail) balancedGain100Cap92 142000 100 92 1900000 0 screenA185700Rows00000_16384 = true :=
  screenA185700Block00000_16384.quantiles
theorem screenA185700Meta : checkEndpointMeta 3430717846241700000 ⟨8000000,8000000⟩ 0 screenA185700Rows00000_16384 = true :=
  screenA185700Block00000_16384.metadata
theorem screenA185700Moments : screenA185700Parameters.cutBounds.Block 142000 24
    (fastRoundedRows 142000 24 0 screenA185700Rows00000_16384) MomentAccumulator.empty
    screenA185700Boundary00000.lowSuffix screenA185700Boundary16384.highPrefix MomentAccumulator.empty :=
  screenA185700Block00000_16384.moments

end V8.RealModel.ScreenGrid
