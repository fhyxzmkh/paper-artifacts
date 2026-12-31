import V8Math.ScreenA135500Data00000
import V8Math.ScreenA135500Data00512
import V8Math.ScreenA135500Data01024
import V8Math.ScreenA135500Data01536
import V8Math.ScreenA135500Data02048
import V8Math.ScreenA135500Data02560
import V8Math.ScreenA135500Data03072
import V8Math.ScreenA135500Data03584
import V8Math.ScreenA135500Data04096
import V8Math.ScreenA135500Data04608
import V8Math.ScreenA135500Data05120
import V8Math.ScreenA135500Data05632
import V8Math.ScreenA135500Data06144
import V8Math.ScreenA135500Data06656
import V8Math.ScreenA135500Data07168
import V8Math.ScreenA135500Data07680
import V8Math.ScreenA135500Data08192
import V8Math.ScreenA135500Data08704
import V8Math.ScreenA135500Data09216
import V8Math.ScreenA135500Data09728
import V8Math.ScreenA135500Data10240
import V8Math.ScreenA135500Data10752
import V8Math.ScreenA135500Data11264
import V8Math.ScreenA135500Data11776
import V8Math.ScreenA135500Data12288
import V8Math.ScreenA135500Data12800
import V8Math.ScreenA135500Data13312
import V8Math.ScreenA135500Data13824
import V8Math.ScreenA135500Data14336
import V8Math.ScreenA135500Data14848
import V8Math.ScreenA135500Data15360
import V8Math.ScreenA135500Data15872

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA135500Rows00000_01024 : List CellEndpoint := screenA135500Rows00000_00512++screenA135500Rows00512_01024
theorem screenA135500Block00000_01024 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00000 screenA135500Boundary01024 screenA135500Rows00000_01024 :=
  screenA135500Block00000_00512.append screenA135500Block00512_01024

def screenA135500Rows01024_02048 : List CellEndpoint := screenA135500Rows01024_01536++screenA135500Rows01536_02048
theorem screenA135500Block01024_02048 : GridCertificateBlock screenA135500Parameters screenA135500Boundary01024 screenA135500Boundary02048 screenA135500Rows01024_02048 :=
  screenA135500Block01024_01536.append screenA135500Block01536_02048

def screenA135500Rows00000_02048 : List CellEndpoint := screenA135500Rows00000_01024++screenA135500Rows01024_02048
theorem screenA135500Block00000_02048 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00000 screenA135500Boundary02048 screenA135500Rows00000_02048 :=
  screenA135500Block00000_01024.append screenA135500Block01024_02048

def screenA135500Rows02048_03072 : List CellEndpoint := screenA135500Rows02048_02560++screenA135500Rows02560_03072
theorem screenA135500Block02048_03072 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02048 screenA135500Boundary03072 screenA135500Rows02048_03072 :=
  screenA135500Block02048_02560.append screenA135500Block02560_03072

def screenA135500Rows03072_04096 : List CellEndpoint := screenA135500Rows03072_03584++screenA135500Rows03584_04096
theorem screenA135500Block03072_04096 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03072 screenA135500Boundary04096 screenA135500Rows03072_04096 :=
  screenA135500Block03072_03584.append screenA135500Block03584_04096

def screenA135500Rows02048_04096 : List CellEndpoint := screenA135500Rows02048_03072++screenA135500Rows03072_04096
theorem screenA135500Block02048_04096 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02048 screenA135500Boundary04096 screenA135500Rows02048_04096 :=
  screenA135500Block02048_03072.append screenA135500Block03072_04096

def screenA135500Rows00000_04096 : List CellEndpoint := screenA135500Rows00000_02048++screenA135500Rows02048_04096
theorem screenA135500Block00000_04096 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00000 screenA135500Boundary04096 screenA135500Rows00000_04096 :=
  screenA135500Block00000_02048.append screenA135500Block02048_04096

def screenA135500Rows04096_05120 : List CellEndpoint := screenA135500Rows04096_04608++screenA135500Rows04608_05120
theorem screenA135500Block04096_05120 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04096 screenA135500Boundary05120 screenA135500Rows04096_05120 :=
  screenA135500Block04096_04608.append screenA135500Block04608_05120

def screenA135500Rows05120_06144 : List CellEndpoint := screenA135500Rows05120_05632++screenA135500Rows05632_06144
theorem screenA135500Block05120_06144 : GridCertificateBlock screenA135500Parameters screenA135500Boundary05120 screenA135500Boundary06144 screenA135500Rows05120_06144 :=
  screenA135500Block05120_05632.append screenA135500Block05632_06144

def screenA135500Rows04096_06144 : List CellEndpoint := screenA135500Rows04096_05120++screenA135500Rows05120_06144
theorem screenA135500Block04096_06144 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04096 screenA135500Boundary06144 screenA135500Rows04096_06144 :=
  screenA135500Block04096_05120.append screenA135500Block05120_06144

def screenA135500Rows06144_07168 : List CellEndpoint := screenA135500Rows06144_06656++screenA135500Rows06656_07168
theorem screenA135500Block06144_07168 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06144 screenA135500Boundary07168 screenA135500Rows06144_07168 :=
  screenA135500Block06144_06656.append screenA135500Block06656_07168

def screenA135500Rows07168_08192 : List CellEndpoint := screenA135500Rows07168_07680++screenA135500Rows07680_08192
theorem screenA135500Block07168_08192 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07168 screenA135500Boundary08192 screenA135500Rows07168_08192 :=
  screenA135500Block07168_07680.append screenA135500Block07680_08192

def screenA135500Rows06144_08192 : List CellEndpoint := screenA135500Rows06144_07168++screenA135500Rows07168_08192
theorem screenA135500Block06144_08192 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06144 screenA135500Boundary08192 screenA135500Rows06144_08192 :=
  screenA135500Block06144_07168.append screenA135500Block07168_08192

def screenA135500Rows04096_08192 : List CellEndpoint := screenA135500Rows04096_06144++screenA135500Rows06144_08192
theorem screenA135500Block04096_08192 : GridCertificateBlock screenA135500Parameters screenA135500Boundary04096 screenA135500Boundary08192 screenA135500Rows04096_08192 :=
  screenA135500Block04096_06144.append screenA135500Block06144_08192

def screenA135500Rows00000_08192 : List CellEndpoint := screenA135500Rows00000_04096++screenA135500Rows04096_08192
theorem screenA135500Block00000_08192 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00000 screenA135500Boundary08192 screenA135500Rows00000_08192 :=
  screenA135500Block00000_04096.append screenA135500Block04096_08192

def screenA135500Rows08192_09216 : List CellEndpoint := screenA135500Rows08192_08704++screenA135500Rows08704_09216
theorem screenA135500Block08192_09216 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08192 screenA135500Boundary09216 screenA135500Rows08192_09216 :=
  screenA135500Block08192_08704.append screenA135500Block08704_09216

def screenA135500Rows09216_10240 : List CellEndpoint := screenA135500Rows09216_09728++screenA135500Rows09728_10240
theorem screenA135500Block09216_10240 : GridCertificateBlock screenA135500Parameters screenA135500Boundary09216 screenA135500Boundary10240 screenA135500Rows09216_10240 :=
  screenA135500Block09216_09728.append screenA135500Block09728_10240

def screenA135500Rows08192_10240 : List CellEndpoint := screenA135500Rows08192_09216++screenA135500Rows09216_10240
theorem screenA135500Block08192_10240 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08192 screenA135500Boundary10240 screenA135500Rows08192_10240 :=
  screenA135500Block08192_09216.append screenA135500Block09216_10240

def screenA135500Rows10240_11264 : List CellEndpoint := screenA135500Rows10240_10752++screenA135500Rows10752_11264
theorem screenA135500Block10240_11264 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10240 screenA135500Boundary11264 screenA135500Rows10240_11264 :=
  screenA135500Block10240_10752.append screenA135500Block10752_11264

def screenA135500Rows11264_12288 : List CellEndpoint := screenA135500Rows11264_11776++screenA135500Rows11776_12288
theorem screenA135500Block11264_12288 : GridCertificateBlock screenA135500Parameters screenA135500Boundary11264 screenA135500Boundary12288 screenA135500Rows11264_12288 :=
  screenA135500Block11264_11776.append screenA135500Block11776_12288

def screenA135500Rows10240_12288 : List CellEndpoint := screenA135500Rows10240_11264++screenA135500Rows11264_12288
theorem screenA135500Block10240_12288 : GridCertificateBlock screenA135500Parameters screenA135500Boundary10240 screenA135500Boundary12288 screenA135500Rows10240_12288 :=
  screenA135500Block10240_11264.append screenA135500Block11264_12288

def screenA135500Rows08192_12288 : List CellEndpoint := screenA135500Rows08192_10240++screenA135500Rows10240_12288
theorem screenA135500Block08192_12288 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08192 screenA135500Boundary12288 screenA135500Rows08192_12288 :=
  screenA135500Block08192_10240.append screenA135500Block10240_12288

def screenA135500Rows12288_13312 : List CellEndpoint := screenA135500Rows12288_12800++screenA135500Rows12800_13312
theorem screenA135500Block12288_13312 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12288 screenA135500Boundary13312 screenA135500Rows12288_13312 :=
  screenA135500Block12288_12800.append screenA135500Block12800_13312

def screenA135500Rows13312_14336 : List CellEndpoint := screenA135500Rows13312_13824++screenA135500Rows13824_14336
theorem screenA135500Block13312_14336 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13312 screenA135500Boundary14336 screenA135500Rows13312_14336 :=
  screenA135500Block13312_13824.append screenA135500Block13824_14336

def screenA135500Rows12288_14336 : List CellEndpoint := screenA135500Rows12288_13312++screenA135500Rows13312_14336
theorem screenA135500Block12288_14336 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12288 screenA135500Boundary14336 screenA135500Rows12288_14336 :=
  screenA135500Block12288_13312.append screenA135500Block13312_14336

def screenA135500Rows14336_15360 : List CellEndpoint := screenA135500Rows14336_14848++screenA135500Rows14848_15360
theorem screenA135500Block14336_15360 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14336 screenA135500Boundary15360 screenA135500Rows14336_15360 :=
  screenA135500Block14336_14848.append screenA135500Block14848_15360

def screenA135500Rows15360_16384 : List CellEndpoint := screenA135500Rows15360_15872++screenA135500Rows15872_16384
theorem screenA135500Block15360_16384 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15360 screenA135500Boundary16384 screenA135500Rows15360_16384 :=
  screenA135500Block15360_15872.append screenA135500Block15872_16384

def screenA135500Rows14336_16384 : List CellEndpoint := screenA135500Rows14336_15360++screenA135500Rows15360_16384
theorem screenA135500Block14336_16384 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14336 screenA135500Boundary16384 screenA135500Rows14336_16384 :=
  screenA135500Block14336_15360.append screenA135500Block15360_16384

def screenA135500Rows12288_16384 : List CellEndpoint := screenA135500Rows12288_14336++screenA135500Rows14336_16384
theorem screenA135500Block12288_16384 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12288 screenA135500Boundary16384 screenA135500Rows12288_16384 :=
  screenA135500Block12288_14336.append screenA135500Block14336_16384

def screenA135500Rows08192_16384 : List CellEndpoint := screenA135500Rows08192_12288++screenA135500Rows12288_16384
theorem screenA135500Block08192_16384 : GridCertificateBlock screenA135500Parameters screenA135500Boundary08192 screenA135500Boundary16384 screenA135500Rows08192_16384 :=
  screenA135500Block08192_12288.append screenA135500Block12288_16384

def screenA135500Rows00000_16384 : List CellEndpoint := screenA135500Rows00000_08192++screenA135500Rows08192_16384
theorem screenA135500Block00000_16384 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00000 screenA135500Boundary16384 screenA135500Rows00000_16384 :=
  screenA135500Block00000_08192.append screenA135500Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenA135500Length : screenA135500Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenA135500Block00000_16384 rfl rfl
theorem screenA135500Cells : checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 0 screenA135500Rows00000_16384 = true :=
  screenA135500Block00000_16384.quantiles
theorem screenA135500Meta : checkEndpointMeta 3550679698011670000 ⟨8000000,8000000⟩ 0 screenA135500Rows00000_16384 = true :=
  screenA135500Block00000_16384.metadata
theorem screenA135500Moments : screenA135500Parameters.cutBounds.Block 102000 23
    (fastRoundedRows 102000 23 0 screenA135500Rows00000_16384) MomentAccumulator.empty
    screenA135500Boundary00000.lowSuffix screenA135500Boundary16384.highPrefix MomentAccumulator.empty :=
  screenA135500Block00000_16384.moments

end V8.RealModel.ScreenGrid
