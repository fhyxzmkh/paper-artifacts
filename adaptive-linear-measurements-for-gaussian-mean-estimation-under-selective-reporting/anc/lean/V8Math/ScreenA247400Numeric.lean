import V8Math.ScreenA247400Data00000
import V8Math.ScreenA247400Data00512
import V8Math.ScreenA247400Data01024
import V8Math.ScreenA247400Data01536
import V8Math.ScreenA247400Data02048
import V8Math.ScreenA247400Data02560
import V8Math.ScreenA247400Data03072
import V8Math.ScreenA247400Data03584
import V8Math.ScreenA247400Data04096
import V8Math.ScreenA247400Data04608
import V8Math.ScreenA247400Data05120
import V8Math.ScreenA247400Data05632
import V8Math.ScreenA247400Data06144
import V8Math.ScreenA247400Data06656
import V8Math.ScreenA247400Data07168
import V8Math.ScreenA247400Data07680
import V8Math.ScreenA247400Data08192
import V8Math.ScreenA247400Data08704
import V8Math.ScreenA247400Data09216
import V8Math.ScreenA247400Data09728
import V8Math.ScreenA247400Data10240
import V8Math.ScreenA247400Data10752
import V8Math.ScreenA247400Data11264
import V8Math.ScreenA247400Data11776
import V8Math.ScreenA247400Data12288
import V8Math.ScreenA247400Data12800
import V8Math.ScreenA247400Data13312
import V8Math.ScreenA247400Data13824
import V8Math.ScreenA247400Data14336
import V8Math.ScreenA247400Data14848
import V8Math.ScreenA247400Data15360
import V8Math.ScreenA247400Data15872

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA247400Rows00000_01024 : List CellEndpoint := screenA247400Rows00000_00512++screenA247400Rows00512_01024
theorem screenA247400Block00000_01024 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00000 screenA247400Boundary01024 screenA247400Rows00000_01024 :=
  screenA247400Block00000_00512.append screenA247400Block00512_01024

def screenA247400Rows01024_02048 : List CellEndpoint := screenA247400Rows01024_01536++screenA247400Rows01536_02048
theorem screenA247400Block01024_02048 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01024 screenA247400Boundary02048 screenA247400Rows01024_02048 :=
  screenA247400Block01024_01536.append screenA247400Block01536_02048

def screenA247400Rows00000_02048 : List CellEndpoint := screenA247400Rows00000_01024++screenA247400Rows01024_02048
theorem screenA247400Block00000_02048 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00000 screenA247400Boundary02048 screenA247400Rows00000_02048 :=
  screenA247400Block00000_01024.append screenA247400Block01024_02048

def screenA247400Rows02048_03072 : List CellEndpoint := screenA247400Rows02048_02560++screenA247400Rows02560_03072
theorem screenA247400Block02048_03072 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02048 screenA247400Boundary03072 screenA247400Rows02048_03072 :=
  screenA247400Block02048_02560.append screenA247400Block02560_03072

def screenA247400Rows03072_04096 : List CellEndpoint := screenA247400Rows03072_03584++screenA247400Rows03584_04096
theorem screenA247400Block03072_04096 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03072 screenA247400Boundary04096 screenA247400Rows03072_04096 :=
  screenA247400Block03072_03584.append screenA247400Block03584_04096

def screenA247400Rows02048_04096 : List CellEndpoint := screenA247400Rows02048_03072++screenA247400Rows03072_04096
theorem screenA247400Block02048_04096 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02048 screenA247400Boundary04096 screenA247400Rows02048_04096 :=
  screenA247400Block02048_03072.append screenA247400Block03072_04096

def screenA247400Rows00000_04096 : List CellEndpoint := screenA247400Rows00000_02048++screenA247400Rows02048_04096
theorem screenA247400Block00000_04096 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00000 screenA247400Boundary04096 screenA247400Rows00000_04096 :=
  screenA247400Block00000_02048.append screenA247400Block02048_04096

def screenA247400Rows04096_05120 : List CellEndpoint := screenA247400Rows04096_04608++screenA247400Rows04608_05120
theorem screenA247400Block04096_05120 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04096 screenA247400Boundary05120 screenA247400Rows04096_05120 :=
  screenA247400Block04096_04608.append screenA247400Block04608_05120

def screenA247400Rows05120_06144 : List CellEndpoint := screenA247400Rows05120_05632++screenA247400Rows05632_06144
theorem screenA247400Block05120_06144 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05120 screenA247400Boundary06144 screenA247400Rows05120_06144 :=
  screenA247400Block05120_05632.append screenA247400Block05632_06144

def screenA247400Rows04096_06144 : List CellEndpoint := screenA247400Rows04096_05120++screenA247400Rows05120_06144
theorem screenA247400Block04096_06144 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04096 screenA247400Boundary06144 screenA247400Rows04096_06144 :=
  screenA247400Block04096_05120.append screenA247400Block05120_06144

def screenA247400Rows06144_07168 : List CellEndpoint := screenA247400Rows06144_06656++screenA247400Rows06656_07168
theorem screenA247400Block06144_07168 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06144 screenA247400Boundary07168 screenA247400Rows06144_07168 :=
  screenA247400Block06144_06656.append screenA247400Block06656_07168

def screenA247400Rows07168_08192 : List CellEndpoint := screenA247400Rows07168_07680++screenA247400Rows07680_08192
theorem screenA247400Block07168_08192 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07168 screenA247400Boundary08192 screenA247400Rows07168_08192 :=
  screenA247400Block07168_07680.append screenA247400Block07680_08192

def screenA247400Rows06144_08192 : List CellEndpoint := screenA247400Rows06144_07168++screenA247400Rows07168_08192
theorem screenA247400Block06144_08192 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06144 screenA247400Boundary08192 screenA247400Rows06144_08192 :=
  screenA247400Block06144_07168.append screenA247400Block07168_08192

def screenA247400Rows04096_08192 : List CellEndpoint := screenA247400Rows04096_06144++screenA247400Rows06144_08192
theorem screenA247400Block04096_08192 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04096 screenA247400Boundary08192 screenA247400Rows04096_08192 :=
  screenA247400Block04096_06144.append screenA247400Block06144_08192

def screenA247400Rows00000_08192 : List CellEndpoint := screenA247400Rows00000_04096++screenA247400Rows04096_08192
theorem screenA247400Block00000_08192 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00000 screenA247400Boundary08192 screenA247400Rows00000_08192 :=
  screenA247400Block00000_04096.append screenA247400Block04096_08192

def screenA247400Rows08192_09216 : List CellEndpoint := screenA247400Rows08192_08704++screenA247400Rows08704_09216
theorem screenA247400Block08192_09216 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08192 screenA247400Boundary09216 screenA247400Rows08192_09216 :=
  screenA247400Block08192_08704.append screenA247400Block08704_09216

def screenA247400Rows09216_10240 : List CellEndpoint := screenA247400Rows09216_09728++screenA247400Rows09728_10240
theorem screenA247400Block09216_10240 : GridCertificateBlock screenA247400Parameters screenA247400Boundary09216 screenA247400Boundary10240 screenA247400Rows09216_10240 :=
  screenA247400Block09216_09728.append screenA247400Block09728_10240

def screenA247400Rows08192_10240 : List CellEndpoint := screenA247400Rows08192_09216++screenA247400Rows09216_10240
theorem screenA247400Block08192_10240 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08192 screenA247400Boundary10240 screenA247400Rows08192_10240 :=
  screenA247400Block08192_09216.append screenA247400Block09216_10240

def screenA247400Rows10240_11264 : List CellEndpoint := screenA247400Rows10240_10752++screenA247400Rows10752_11264
theorem screenA247400Block10240_11264 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10240 screenA247400Boundary11264 screenA247400Rows10240_11264 :=
  screenA247400Block10240_10752.append screenA247400Block10752_11264

def screenA247400Rows11264_12288 : List CellEndpoint := screenA247400Rows11264_11776++screenA247400Rows11776_12288
theorem screenA247400Block11264_12288 : GridCertificateBlock screenA247400Parameters screenA247400Boundary11264 screenA247400Boundary12288 screenA247400Rows11264_12288 :=
  screenA247400Block11264_11776.append screenA247400Block11776_12288

def screenA247400Rows10240_12288 : List CellEndpoint := screenA247400Rows10240_11264++screenA247400Rows11264_12288
theorem screenA247400Block10240_12288 : GridCertificateBlock screenA247400Parameters screenA247400Boundary10240 screenA247400Boundary12288 screenA247400Rows10240_12288 :=
  screenA247400Block10240_11264.append screenA247400Block11264_12288

def screenA247400Rows08192_12288 : List CellEndpoint := screenA247400Rows08192_10240++screenA247400Rows10240_12288
theorem screenA247400Block08192_12288 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08192 screenA247400Boundary12288 screenA247400Rows08192_12288 :=
  screenA247400Block08192_10240.append screenA247400Block10240_12288

def screenA247400Rows12288_13312 : List CellEndpoint := screenA247400Rows12288_12800++screenA247400Rows12800_13312
theorem screenA247400Block12288_13312 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12288 screenA247400Boundary13312 screenA247400Rows12288_13312 :=
  screenA247400Block12288_12800.append screenA247400Block12800_13312

def screenA247400Rows13312_14336 : List CellEndpoint := screenA247400Rows13312_13824++screenA247400Rows13824_14336
theorem screenA247400Block13312_14336 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13312 screenA247400Boundary14336 screenA247400Rows13312_14336 :=
  screenA247400Block13312_13824.append screenA247400Block13824_14336

def screenA247400Rows12288_14336 : List CellEndpoint := screenA247400Rows12288_13312++screenA247400Rows13312_14336
theorem screenA247400Block12288_14336 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12288 screenA247400Boundary14336 screenA247400Rows12288_14336 :=
  screenA247400Block12288_13312.append screenA247400Block13312_14336

def screenA247400Rows14336_15360 : List CellEndpoint := screenA247400Rows14336_14848++screenA247400Rows14848_15360
theorem screenA247400Block14336_15360 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14336 screenA247400Boundary15360 screenA247400Rows14336_15360 :=
  screenA247400Block14336_14848.append screenA247400Block14848_15360

def screenA247400Rows15360_16384 : List CellEndpoint := screenA247400Rows15360_15872++screenA247400Rows15872_16384
theorem screenA247400Block15360_16384 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15360 screenA247400Boundary16384 screenA247400Rows15360_16384 :=
  screenA247400Block15360_15872.append screenA247400Block15872_16384

def screenA247400Rows14336_16384 : List CellEndpoint := screenA247400Rows14336_15360++screenA247400Rows15360_16384
theorem screenA247400Block14336_16384 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14336 screenA247400Boundary16384 screenA247400Rows14336_16384 :=
  screenA247400Block14336_15360.append screenA247400Block15360_16384

def screenA247400Rows12288_16384 : List CellEndpoint := screenA247400Rows12288_14336++screenA247400Rows14336_16384
theorem screenA247400Block12288_16384 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12288 screenA247400Boundary16384 screenA247400Rows12288_16384 :=
  screenA247400Block12288_14336.append screenA247400Block14336_16384

def screenA247400Rows08192_16384 : List CellEndpoint := screenA247400Rows08192_12288++screenA247400Rows12288_16384
theorem screenA247400Block08192_16384 : GridCertificateBlock screenA247400Parameters screenA247400Boundary08192 screenA247400Boundary16384 screenA247400Rows08192_16384 :=
  screenA247400Block08192_12288.append screenA247400Block12288_16384

def screenA247400Rows00000_16384 : List CellEndpoint := screenA247400Rows00000_08192++screenA247400Rows08192_16384
theorem screenA247400Block00000_16384 : GridCertificateBlock screenA247400Parameters screenA247400Boundary00000 screenA247400Boundary16384 screenA247400Rows00000_16384 :=
  screenA247400Block00000_08192.append screenA247400Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenA247400Length : screenA247400Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenA247400Block00000_16384 rfl rfl
theorem screenA247400Cells : checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 0 screenA247400Rows00000_16384 = true :=
  screenA247400Block00000_16384.quantiles
theorem screenA247400Meta : checkEndpointMeta 3362378350446850000 ⟨8000000,8000000⟩ 0 screenA247400Rows00000_16384 = true :=
  screenA247400Block00000_16384.metadata
theorem screenA247400Moments : screenA247400Parameters.cutBounds.Block 193000 26
    (fastRoundedRows 193000 26 0 screenA247400Rows00000_16384) MomentAccumulator.empty
    screenA247400Boundary00000.lowSuffix screenA247400Boundary16384.highPrefix MomentAccumulator.empty :=
  screenA247400Block00000_16384.moments

end V8.RealModel.ScreenGrid
