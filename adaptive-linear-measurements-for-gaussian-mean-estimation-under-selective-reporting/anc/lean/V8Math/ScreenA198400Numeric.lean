import V8Math.ScreenA198400Data00000
import V8Math.ScreenA198400Data00512
import V8Math.ScreenA198400Data01024
import V8Math.ScreenA198400Data01536
import V8Math.ScreenA198400Data02048
import V8Math.ScreenA198400Data02560
import V8Math.ScreenA198400Data03072
import V8Math.ScreenA198400Data03584
import V8Math.ScreenA198400Data04096
import V8Math.ScreenA198400Data04608
import V8Math.ScreenA198400Data05120
import V8Math.ScreenA198400Data05632
import V8Math.ScreenA198400Data06144
import V8Math.ScreenA198400Data06656
import V8Math.ScreenA198400Data07168
import V8Math.ScreenA198400Data07680
import V8Math.ScreenA198400Data08192
import V8Math.ScreenA198400Data08704
import V8Math.ScreenA198400Data09216
import V8Math.ScreenA198400Data09728
import V8Math.ScreenA198400Data10240
import V8Math.ScreenA198400Data10752
import V8Math.ScreenA198400Data11264
import V8Math.ScreenA198400Data11776
import V8Math.ScreenA198400Data12288
import V8Math.ScreenA198400Data12800
import V8Math.ScreenA198400Data13312
import V8Math.ScreenA198400Data13824
import V8Math.ScreenA198400Data14336
import V8Math.ScreenA198400Data14848
import V8Math.ScreenA198400Data15360
import V8Math.ScreenA198400Data15872

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA198400Rows00000_01024 : List CellEndpoint := screenA198400Rows00000_00512++screenA198400Rows00512_01024
theorem screenA198400Block00000_01024 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00000 screenA198400Boundary01024 screenA198400Rows00000_01024 :=
  screenA198400Block00000_00512.append screenA198400Block00512_01024

def screenA198400Rows01024_02048 : List CellEndpoint := screenA198400Rows01024_01536++screenA198400Rows01536_02048
theorem screenA198400Block01024_02048 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01024 screenA198400Boundary02048 screenA198400Rows01024_02048 :=
  screenA198400Block01024_01536.append screenA198400Block01536_02048

def screenA198400Rows00000_02048 : List CellEndpoint := screenA198400Rows00000_01024++screenA198400Rows01024_02048
theorem screenA198400Block00000_02048 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00000 screenA198400Boundary02048 screenA198400Rows00000_02048 :=
  screenA198400Block00000_01024.append screenA198400Block01024_02048

def screenA198400Rows02048_03072 : List CellEndpoint := screenA198400Rows02048_02560++screenA198400Rows02560_03072
theorem screenA198400Block02048_03072 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02048 screenA198400Boundary03072 screenA198400Rows02048_03072 :=
  screenA198400Block02048_02560.append screenA198400Block02560_03072

def screenA198400Rows03072_04096 : List CellEndpoint := screenA198400Rows03072_03584++screenA198400Rows03584_04096
theorem screenA198400Block03072_04096 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03072 screenA198400Boundary04096 screenA198400Rows03072_04096 :=
  screenA198400Block03072_03584.append screenA198400Block03584_04096

def screenA198400Rows02048_04096 : List CellEndpoint := screenA198400Rows02048_03072++screenA198400Rows03072_04096
theorem screenA198400Block02048_04096 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02048 screenA198400Boundary04096 screenA198400Rows02048_04096 :=
  screenA198400Block02048_03072.append screenA198400Block03072_04096

def screenA198400Rows00000_04096 : List CellEndpoint := screenA198400Rows00000_02048++screenA198400Rows02048_04096
theorem screenA198400Block00000_04096 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00000 screenA198400Boundary04096 screenA198400Rows00000_04096 :=
  screenA198400Block00000_02048.append screenA198400Block02048_04096

def screenA198400Rows04096_05120 : List CellEndpoint := screenA198400Rows04096_04608++screenA198400Rows04608_05120
theorem screenA198400Block04096_05120 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04096 screenA198400Boundary05120 screenA198400Rows04096_05120 :=
  screenA198400Block04096_04608.append screenA198400Block04608_05120

def screenA198400Rows05120_06144 : List CellEndpoint := screenA198400Rows05120_05632++screenA198400Rows05632_06144
theorem screenA198400Block05120_06144 : GridCertificateBlock screenA198400Parameters screenA198400Boundary05120 screenA198400Boundary06144 screenA198400Rows05120_06144 :=
  screenA198400Block05120_05632.append screenA198400Block05632_06144

def screenA198400Rows04096_06144 : List CellEndpoint := screenA198400Rows04096_05120++screenA198400Rows05120_06144
theorem screenA198400Block04096_06144 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04096 screenA198400Boundary06144 screenA198400Rows04096_06144 :=
  screenA198400Block04096_05120.append screenA198400Block05120_06144

def screenA198400Rows06144_07168 : List CellEndpoint := screenA198400Rows06144_06656++screenA198400Rows06656_07168
theorem screenA198400Block06144_07168 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06144 screenA198400Boundary07168 screenA198400Rows06144_07168 :=
  screenA198400Block06144_06656.append screenA198400Block06656_07168

def screenA198400Rows07168_08192 : List CellEndpoint := screenA198400Rows07168_07680++screenA198400Rows07680_08192
theorem screenA198400Block07168_08192 : GridCertificateBlock screenA198400Parameters screenA198400Boundary07168 screenA198400Boundary08192 screenA198400Rows07168_08192 :=
  screenA198400Block07168_07680.append screenA198400Block07680_08192

def screenA198400Rows06144_08192 : List CellEndpoint := screenA198400Rows06144_07168++screenA198400Rows07168_08192
theorem screenA198400Block06144_08192 : GridCertificateBlock screenA198400Parameters screenA198400Boundary06144 screenA198400Boundary08192 screenA198400Rows06144_08192 :=
  screenA198400Block06144_07168.append screenA198400Block07168_08192

def screenA198400Rows04096_08192 : List CellEndpoint := screenA198400Rows04096_06144++screenA198400Rows06144_08192
theorem screenA198400Block04096_08192 : GridCertificateBlock screenA198400Parameters screenA198400Boundary04096 screenA198400Boundary08192 screenA198400Rows04096_08192 :=
  screenA198400Block04096_06144.append screenA198400Block06144_08192

def screenA198400Rows00000_08192 : List CellEndpoint := screenA198400Rows00000_04096++screenA198400Rows04096_08192
theorem screenA198400Block00000_08192 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00000 screenA198400Boundary08192 screenA198400Rows00000_08192 :=
  screenA198400Block00000_04096.append screenA198400Block04096_08192

def screenA198400Rows08192_09216 : List CellEndpoint := screenA198400Rows08192_08704++screenA198400Rows08704_09216
theorem screenA198400Block08192_09216 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08192 screenA198400Boundary09216 screenA198400Rows08192_09216 :=
  screenA198400Block08192_08704.append screenA198400Block08704_09216

def screenA198400Rows09216_10240 : List CellEndpoint := screenA198400Rows09216_09728++screenA198400Rows09728_10240
theorem screenA198400Block09216_10240 : GridCertificateBlock screenA198400Parameters screenA198400Boundary09216 screenA198400Boundary10240 screenA198400Rows09216_10240 :=
  screenA198400Block09216_09728.append screenA198400Block09728_10240

def screenA198400Rows08192_10240 : List CellEndpoint := screenA198400Rows08192_09216++screenA198400Rows09216_10240
theorem screenA198400Block08192_10240 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08192 screenA198400Boundary10240 screenA198400Rows08192_10240 :=
  screenA198400Block08192_09216.append screenA198400Block09216_10240

def screenA198400Rows10240_11264 : List CellEndpoint := screenA198400Rows10240_10752++screenA198400Rows10752_11264
theorem screenA198400Block10240_11264 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10240 screenA198400Boundary11264 screenA198400Rows10240_11264 :=
  screenA198400Block10240_10752.append screenA198400Block10752_11264

def screenA198400Rows11264_12288 : List CellEndpoint := screenA198400Rows11264_11776++screenA198400Rows11776_12288
theorem screenA198400Block11264_12288 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11264 screenA198400Boundary12288 screenA198400Rows11264_12288 :=
  screenA198400Block11264_11776.append screenA198400Block11776_12288

def screenA198400Rows10240_12288 : List CellEndpoint := screenA198400Rows10240_11264++screenA198400Rows11264_12288
theorem screenA198400Block10240_12288 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10240 screenA198400Boundary12288 screenA198400Rows10240_12288 :=
  screenA198400Block10240_11264.append screenA198400Block11264_12288

def screenA198400Rows08192_12288 : List CellEndpoint := screenA198400Rows08192_10240++screenA198400Rows10240_12288
theorem screenA198400Block08192_12288 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08192 screenA198400Boundary12288 screenA198400Rows08192_12288 :=
  screenA198400Block08192_10240.append screenA198400Block10240_12288

def screenA198400Rows12288_13312 : List CellEndpoint := screenA198400Rows12288_12800++screenA198400Rows12800_13312
theorem screenA198400Block12288_13312 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12288 screenA198400Boundary13312 screenA198400Rows12288_13312 :=
  screenA198400Block12288_12800.append screenA198400Block12800_13312

def screenA198400Rows13312_14336 : List CellEndpoint := screenA198400Rows13312_13824++screenA198400Rows13824_14336
theorem screenA198400Block13312_14336 : GridCertificateBlock screenA198400Parameters screenA198400Boundary13312 screenA198400Boundary14336 screenA198400Rows13312_14336 :=
  screenA198400Block13312_13824.append screenA198400Block13824_14336

def screenA198400Rows12288_14336 : List CellEndpoint := screenA198400Rows12288_13312++screenA198400Rows13312_14336
theorem screenA198400Block12288_14336 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12288 screenA198400Boundary14336 screenA198400Rows12288_14336 :=
  screenA198400Block12288_13312.append screenA198400Block13312_14336

def screenA198400Rows14336_15360 : List CellEndpoint := screenA198400Rows14336_14848++screenA198400Rows14848_15360
theorem screenA198400Block14336_15360 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14336 screenA198400Boundary15360 screenA198400Rows14336_15360 :=
  screenA198400Block14336_14848.append screenA198400Block14848_15360

def screenA198400Rows15360_16384 : List CellEndpoint := screenA198400Rows15360_15872++screenA198400Rows15872_16384
theorem screenA198400Block15360_16384 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15360 screenA198400Boundary16384 screenA198400Rows15360_16384 :=
  screenA198400Block15360_15872.append screenA198400Block15872_16384

def screenA198400Rows14336_16384 : List CellEndpoint := screenA198400Rows14336_15360++screenA198400Rows15360_16384
theorem screenA198400Block14336_16384 : GridCertificateBlock screenA198400Parameters screenA198400Boundary14336 screenA198400Boundary16384 screenA198400Rows14336_16384 :=
  screenA198400Block14336_15360.append screenA198400Block15360_16384

def screenA198400Rows12288_16384 : List CellEndpoint := screenA198400Rows12288_14336++screenA198400Rows14336_16384
theorem screenA198400Block12288_16384 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12288 screenA198400Boundary16384 screenA198400Rows12288_16384 :=
  screenA198400Block12288_14336.append screenA198400Block14336_16384

def screenA198400Rows08192_16384 : List CellEndpoint := screenA198400Rows08192_12288++screenA198400Rows12288_16384
theorem screenA198400Block08192_16384 : GridCertificateBlock screenA198400Parameters screenA198400Boundary08192 screenA198400Boundary16384 screenA198400Rows08192_16384 :=
  screenA198400Block08192_12288.append screenA198400Block12288_16384

def screenA198400Rows00000_16384 : List CellEndpoint := screenA198400Rows00000_08192++screenA198400Rows08192_16384
theorem screenA198400Block00000_16384 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00000 screenA198400Boundary16384 screenA198400Rows00000_16384 :=
  screenA198400Block00000_08192.append screenA198400Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenA198400Length : screenA198400Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenA198400Block00000_16384 rfl rfl
theorem screenA198400Cells : checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 0 screenA198400Rows00000_16384 = true :=
  screenA198400Block00000_16384.quantiles
theorem screenA198400Meta : checkEndpointMeta 3430739319767480000 ⟨8000000,8000000⟩ 0 screenA198400Rows00000_16384 = true :=
  screenA198400Block00000_16384.metadata
theorem screenA198400Moments : screenA198400Parameters.cutBounds.Block 153000 25
    (fastRoundedRows 153000 25 0 screenA198400Rows00000_16384) MomentAccumulator.empty
    screenA198400Boundary00000.lowSuffix screenA198400Boundary16384.highPrefix MomentAccumulator.empty :=
  screenA198400Block00000_16384.moments

end V8.RealModel.ScreenGrid
