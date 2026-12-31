import V8Math.ScreenA353500Data00000
import V8Math.ScreenA353500Data00512
import V8Math.ScreenA353500Data01024
import V8Math.ScreenA353500Data01536
import V8Math.ScreenA353500Data02048
import V8Math.ScreenA353500Data02560
import V8Math.ScreenA353500Data03072
import V8Math.ScreenA353500Data03584
import V8Math.ScreenA353500Data04096
import V8Math.ScreenA353500Data04608
import V8Math.ScreenA353500Data05120
import V8Math.ScreenA353500Data05632
import V8Math.ScreenA353500Data06144
import V8Math.ScreenA353500Data06656
import V8Math.ScreenA353500Data07168
import V8Math.ScreenA353500Data07680
import V8Math.ScreenA353500Data08192
import V8Math.ScreenA353500Data08704
import V8Math.ScreenA353500Data09216
import V8Math.ScreenA353500Data09728
import V8Math.ScreenA353500Data10240
import V8Math.ScreenA353500Data10752
import V8Math.ScreenA353500Data11264
import V8Math.ScreenA353500Data11776
import V8Math.ScreenA353500Data12288
import V8Math.ScreenA353500Data12800
import V8Math.ScreenA353500Data13312
import V8Math.ScreenA353500Data13824
import V8Math.ScreenA353500Data14336
import V8Math.ScreenA353500Data14848
import V8Math.ScreenA353500Data15360
import V8Math.ScreenA353500Data15872

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA353500Rows00000_01024 : List CellEndpoint := screenA353500Rows00000_00512++screenA353500Rows00512_01024
theorem screenA353500Block00000_01024 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00000 screenA353500Boundary01024 screenA353500Rows00000_01024 :=
  screenA353500Block00000_00512.append screenA353500Block00512_01024

def screenA353500Rows01024_02048 : List CellEndpoint := screenA353500Rows01024_01536++screenA353500Rows01536_02048
theorem screenA353500Block01024_02048 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01024 screenA353500Boundary02048 screenA353500Rows01024_02048 :=
  screenA353500Block01024_01536.append screenA353500Block01536_02048

def screenA353500Rows00000_02048 : List CellEndpoint := screenA353500Rows00000_01024++screenA353500Rows01024_02048
theorem screenA353500Block00000_02048 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00000 screenA353500Boundary02048 screenA353500Rows00000_02048 :=
  screenA353500Block00000_01024.append screenA353500Block01024_02048

def screenA353500Rows02048_03072 : List CellEndpoint := screenA353500Rows02048_02560++screenA353500Rows02560_03072
theorem screenA353500Block02048_03072 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02048 screenA353500Boundary03072 screenA353500Rows02048_03072 :=
  screenA353500Block02048_02560.append screenA353500Block02560_03072

def screenA353500Rows03072_04096 : List CellEndpoint := screenA353500Rows03072_03584++screenA353500Rows03584_04096
theorem screenA353500Block03072_04096 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03072 screenA353500Boundary04096 screenA353500Rows03072_04096 :=
  screenA353500Block03072_03584.append screenA353500Block03584_04096

def screenA353500Rows02048_04096 : List CellEndpoint := screenA353500Rows02048_03072++screenA353500Rows03072_04096
theorem screenA353500Block02048_04096 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02048 screenA353500Boundary04096 screenA353500Rows02048_04096 :=
  screenA353500Block02048_03072.append screenA353500Block03072_04096

def screenA353500Rows00000_04096 : List CellEndpoint := screenA353500Rows00000_02048++screenA353500Rows02048_04096
theorem screenA353500Block00000_04096 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00000 screenA353500Boundary04096 screenA353500Rows00000_04096 :=
  screenA353500Block00000_02048.append screenA353500Block02048_04096

def screenA353500Rows04096_05120 : List CellEndpoint := screenA353500Rows04096_04608++screenA353500Rows04608_05120
theorem screenA353500Block04096_05120 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04096 screenA353500Boundary05120 screenA353500Rows04096_05120 :=
  screenA353500Block04096_04608.append screenA353500Block04608_05120

def screenA353500Rows05120_06144 : List CellEndpoint := screenA353500Rows05120_05632++screenA353500Rows05632_06144
theorem screenA353500Block05120_06144 : GridCertificateBlock screenA353500Parameters screenA353500Boundary05120 screenA353500Boundary06144 screenA353500Rows05120_06144 :=
  screenA353500Block05120_05632.append screenA353500Block05632_06144

def screenA353500Rows04096_06144 : List CellEndpoint := screenA353500Rows04096_05120++screenA353500Rows05120_06144
theorem screenA353500Block04096_06144 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04096 screenA353500Boundary06144 screenA353500Rows04096_06144 :=
  screenA353500Block04096_05120.append screenA353500Block05120_06144

def screenA353500Rows06144_07168 : List CellEndpoint := screenA353500Rows06144_06656++screenA353500Rows06656_07168
theorem screenA353500Block06144_07168 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06144 screenA353500Boundary07168 screenA353500Rows06144_07168 :=
  screenA353500Block06144_06656.append screenA353500Block06656_07168

def screenA353500Rows07168_08192 : List CellEndpoint := screenA353500Rows07168_07680++screenA353500Rows07680_08192
theorem screenA353500Block07168_08192 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07168 screenA353500Boundary08192 screenA353500Rows07168_08192 :=
  screenA353500Block07168_07680.append screenA353500Block07680_08192

def screenA353500Rows06144_08192 : List CellEndpoint := screenA353500Rows06144_07168++screenA353500Rows07168_08192
theorem screenA353500Block06144_08192 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06144 screenA353500Boundary08192 screenA353500Rows06144_08192 :=
  screenA353500Block06144_07168.append screenA353500Block07168_08192

def screenA353500Rows04096_08192 : List CellEndpoint := screenA353500Rows04096_06144++screenA353500Rows06144_08192
theorem screenA353500Block04096_08192 : GridCertificateBlock screenA353500Parameters screenA353500Boundary04096 screenA353500Boundary08192 screenA353500Rows04096_08192 :=
  screenA353500Block04096_06144.append screenA353500Block06144_08192

def screenA353500Rows00000_08192 : List CellEndpoint := screenA353500Rows00000_04096++screenA353500Rows04096_08192
theorem screenA353500Block00000_08192 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00000 screenA353500Boundary08192 screenA353500Rows00000_08192 :=
  screenA353500Block00000_04096.append screenA353500Block04096_08192

def screenA353500Rows08192_09216 : List CellEndpoint := screenA353500Rows08192_08704++screenA353500Rows08704_09216
theorem screenA353500Block08192_09216 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08192 screenA353500Boundary09216 screenA353500Rows08192_09216 :=
  screenA353500Block08192_08704.append screenA353500Block08704_09216

def screenA353500Rows09216_10240 : List CellEndpoint := screenA353500Rows09216_09728++screenA353500Rows09728_10240
theorem screenA353500Block09216_10240 : GridCertificateBlock screenA353500Parameters screenA353500Boundary09216 screenA353500Boundary10240 screenA353500Rows09216_10240 :=
  screenA353500Block09216_09728.append screenA353500Block09728_10240

def screenA353500Rows08192_10240 : List CellEndpoint := screenA353500Rows08192_09216++screenA353500Rows09216_10240
theorem screenA353500Block08192_10240 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08192 screenA353500Boundary10240 screenA353500Rows08192_10240 :=
  screenA353500Block08192_09216.append screenA353500Block09216_10240

def screenA353500Rows10240_11264 : List CellEndpoint := screenA353500Rows10240_10752++screenA353500Rows10752_11264
theorem screenA353500Block10240_11264 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10240 screenA353500Boundary11264 screenA353500Rows10240_11264 :=
  screenA353500Block10240_10752.append screenA353500Block10752_11264

def screenA353500Rows11264_12288 : List CellEndpoint := screenA353500Rows11264_11776++screenA353500Rows11776_12288
theorem screenA353500Block11264_12288 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11264 screenA353500Boundary12288 screenA353500Rows11264_12288 :=
  screenA353500Block11264_11776.append screenA353500Block11776_12288

def screenA353500Rows10240_12288 : List CellEndpoint := screenA353500Rows10240_11264++screenA353500Rows11264_12288
theorem screenA353500Block10240_12288 : GridCertificateBlock screenA353500Parameters screenA353500Boundary10240 screenA353500Boundary12288 screenA353500Rows10240_12288 :=
  screenA353500Block10240_11264.append screenA353500Block11264_12288

def screenA353500Rows08192_12288 : List CellEndpoint := screenA353500Rows08192_10240++screenA353500Rows10240_12288
theorem screenA353500Block08192_12288 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08192 screenA353500Boundary12288 screenA353500Rows08192_12288 :=
  screenA353500Block08192_10240.append screenA353500Block10240_12288

def screenA353500Rows12288_13312 : List CellEndpoint := screenA353500Rows12288_12800++screenA353500Rows12800_13312
theorem screenA353500Block12288_13312 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12288 screenA353500Boundary13312 screenA353500Rows12288_13312 :=
  screenA353500Block12288_12800.append screenA353500Block12800_13312

def screenA353500Rows13312_14336 : List CellEndpoint := screenA353500Rows13312_13824++screenA353500Rows13824_14336
theorem screenA353500Block13312_14336 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13312 screenA353500Boundary14336 screenA353500Rows13312_14336 :=
  screenA353500Block13312_13824.append screenA353500Block13824_14336

def screenA353500Rows12288_14336 : List CellEndpoint := screenA353500Rows12288_13312++screenA353500Rows13312_14336
theorem screenA353500Block12288_14336 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12288 screenA353500Boundary14336 screenA353500Rows12288_14336 :=
  screenA353500Block12288_13312.append screenA353500Block13312_14336

def screenA353500Rows14336_15360 : List CellEndpoint := screenA353500Rows14336_14848++screenA353500Rows14848_15360
theorem screenA353500Block14336_15360 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14336 screenA353500Boundary15360 screenA353500Rows14336_15360 :=
  screenA353500Block14336_14848.append screenA353500Block14848_15360

def screenA353500Rows15360_16384 : List CellEndpoint := screenA353500Rows15360_15872++screenA353500Rows15872_16384
theorem screenA353500Block15360_16384 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15360 screenA353500Boundary16384 screenA353500Rows15360_16384 :=
  screenA353500Block15360_15872.append screenA353500Block15872_16384

def screenA353500Rows14336_16384 : List CellEndpoint := screenA353500Rows14336_15360++screenA353500Rows15360_16384
theorem screenA353500Block14336_16384 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14336 screenA353500Boundary16384 screenA353500Rows14336_16384 :=
  screenA353500Block14336_15360.append screenA353500Block15360_16384

def screenA353500Rows12288_16384 : List CellEndpoint := screenA353500Rows12288_14336++screenA353500Rows14336_16384
theorem screenA353500Block12288_16384 : GridCertificateBlock screenA353500Parameters screenA353500Boundary12288 screenA353500Boundary16384 screenA353500Rows12288_16384 :=
  screenA353500Block12288_14336.append screenA353500Block14336_16384

def screenA353500Rows08192_16384 : List CellEndpoint := screenA353500Rows08192_12288++screenA353500Rows12288_16384
theorem screenA353500Block08192_16384 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08192 screenA353500Boundary16384 screenA353500Rows08192_16384 :=
  screenA353500Block08192_12288.append screenA353500Block12288_16384

def screenA353500Rows00000_16384 : List CellEndpoint := screenA353500Rows00000_08192++screenA353500Rows08192_16384
theorem screenA353500Block00000_16384 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00000 screenA353500Boundary16384 screenA353500Rows00000_16384 :=
  screenA353500Block00000_08192.append screenA353500Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenA353500Length : screenA353500Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenA353500Block00000_16384 rfl rfl
theorem screenA353500Cells : checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 0 screenA353500Rows00000_16384 = true :=
  screenA353500Block00000_16384.quantiles
theorem screenA353500Meta : checkEndpointMeta 3244800060038460000 ⟨8000000,8000000⟩ 0 screenA353500Rows00000_16384 = true :=
  screenA353500Block00000_16384.metadata
theorem screenA353500Moments : screenA353500Parameters.cutBounds.Block 280000 26
    (fastRoundedRows 280000 26 0 screenA353500Rows00000_16384) MomentAccumulator.empty
    screenA353500Boundary00000.lowSuffix screenA353500Boundary16384.highPrefix MomentAccumulator.empty :=
  screenA353500Block00000_16384.moments

end V8.RealModel.ScreenGrid
