import V8Math.ScreenA114500Data00000
import V8Math.ScreenA114500Data00512
import V8Math.ScreenA114500Data01024
import V8Math.ScreenA114500Data01536
import V8Math.ScreenA114500Data02048
import V8Math.ScreenA114500Data02560
import V8Math.ScreenA114500Data03072
import V8Math.ScreenA114500Data03584
import V8Math.ScreenA114500Data04096
import V8Math.ScreenA114500Data04608
import V8Math.ScreenA114500Data05120
import V8Math.ScreenA114500Data05632
import V8Math.ScreenA114500Data06144
import V8Math.ScreenA114500Data06656
import V8Math.ScreenA114500Data07168
import V8Math.ScreenA114500Data07680
import V8Math.ScreenA114500Data08192
import V8Math.ScreenA114500Data08704
import V8Math.ScreenA114500Data09216
import V8Math.ScreenA114500Data09728
import V8Math.ScreenA114500Data10240
import V8Math.ScreenA114500Data10752
import V8Math.ScreenA114500Data11264
import V8Math.ScreenA114500Data11776
import V8Math.ScreenA114500Data12288
import V8Math.ScreenA114500Data12800
import V8Math.ScreenA114500Data13312
import V8Math.ScreenA114500Data13824
import V8Math.ScreenA114500Data14336
import V8Math.ScreenA114500Data14848
import V8Math.ScreenA114500Data15360
import V8Math.ScreenA114500Data15872

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA114500Rows00000_01024 : List CellEndpoint := screenA114500Rows00000_00512++screenA114500Rows00512_01024
theorem screenA114500Block00000_01024 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00000 screenA114500Boundary01024 screenA114500Rows00000_01024 :=
  screenA114500Block00000_00512.append screenA114500Block00512_01024

def screenA114500Rows01024_02048 : List CellEndpoint := screenA114500Rows01024_01536++screenA114500Rows01536_02048
theorem screenA114500Block01024_02048 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01024 screenA114500Boundary02048 screenA114500Rows01024_02048 :=
  screenA114500Block01024_01536.append screenA114500Block01536_02048

def screenA114500Rows00000_02048 : List CellEndpoint := screenA114500Rows00000_01024++screenA114500Rows01024_02048
theorem screenA114500Block00000_02048 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00000 screenA114500Boundary02048 screenA114500Rows00000_02048 :=
  screenA114500Block00000_01024.append screenA114500Block01024_02048

def screenA114500Rows02048_03072 : List CellEndpoint := screenA114500Rows02048_02560++screenA114500Rows02560_03072
theorem screenA114500Block02048_03072 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02048 screenA114500Boundary03072 screenA114500Rows02048_03072 :=
  screenA114500Block02048_02560.append screenA114500Block02560_03072

def screenA114500Rows03072_04096 : List CellEndpoint := screenA114500Rows03072_03584++screenA114500Rows03584_04096
theorem screenA114500Block03072_04096 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03072 screenA114500Boundary04096 screenA114500Rows03072_04096 :=
  screenA114500Block03072_03584.append screenA114500Block03584_04096

def screenA114500Rows02048_04096 : List CellEndpoint := screenA114500Rows02048_03072++screenA114500Rows03072_04096
theorem screenA114500Block02048_04096 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02048 screenA114500Boundary04096 screenA114500Rows02048_04096 :=
  screenA114500Block02048_03072.append screenA114500Block03072_04096

def screenA114500Rows00000_04096 : List CellEndpoint := screenA114500Rows00000_02048++screenA114500Rows02048_04096
theorem screenA114500Block00000_04096 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00000 screenA114500Boundary04096 screenA114500Rows00000_04096 :=
  screenA114500Block00000_02048.append screenA114500Block02048_04096

def screenA114500Rows04096_05120 : List CellEndpoint := screenA114500Rows04096_04608++screenA114500Rows04608_05120
theorem screenA114500Block04096_05120 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04096 screenA114500Boundary05120 screenA114500Rows04096_05120 :=
  screenA114500Block04096_04608.append screenA114500Block04608_05120

def screenA114500Rows05120_06144 : List CellEndpoint := screenA114500Rows05120_05632++screenA114500Rows05632_06144
theorem screenA114500Block05120_06144 : GridCertificateBlock screenA114500Parameters screenA114500Boundary05120 screenA114500Boundary06144 screenA114500Rows05120_06144 :=
  screenA114500Block05120_05632.append screenA114500Block05632_06144

def screenA114500Rows04096_06144 : List CellEndpoint := screenA114500Rows04096_05120++screenA114500Rows05120_06144
theorem screenA114500Block04096_06144 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04096 screenA114500Boundary06144 screenA114500Rows04096_06144 :=
  screenA114500Block04096_05120.append screenA114500Block05120_06144

def screenA114500Rows06144_07168 : List CellEndpoint := screenA114500Rows06144_06656++screenA114500Rows06656_07168
theorem screenA114500Block06144_07168 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06144 screenA114500Boundary07168 screenA114500Rows06144_07168 :=
  screenA114500Block06144_06656.append screenA114500Block06656_07168

def screenA114500Rows07168_08192 : List CellEndpoint := screenA114500Rows07168_07680++screenA114500Rows07680_08192
theorem screenA114500Block07168_08192 : GridCertificateBlock screenA114500Parameters screenA114500Boundary07168 screenA114500Boundary08192 screenA114500Rows07168_08192 :=
  screenA114500Block07168_07680.append screenA114500Block07680_08192

def screenA114500Rows06144_08192 : List CellEndpoint := screenA114500Rows06144_07168++screenA114500Rows07168_08192
theorem screenA114500Block06144_08192 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06144 screenA114500Boundary08192 screenA114500Rows06144_08192 :=
  screenA114500Block06144_07168.append screenA114500Block07168_08192

def screenA114500Rows04096_08192 : List CellEndpoint := screenA114500Rows04096_06144++screenA114500Rows06144_08192
theorem screenA114500Block04096_08192 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04096 screenA114500Boundary08192 screenA114500Rows04096_08192 :=
  screenA114500Block04096_06144.append screenA114500Block06144_08192

def screenA114500Rows00000_08192 : List CellEndpoint := screenA114500Rows00000_04096++screenA114500Rows04096_08192
theorem screenA114500Block00000_08192 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00000 screenA114500Boundary08192 screenA114500Rows00000_08192 :=
  screenA114500Block00000_04096.append screenA114500Block04096_08192

def screenA114500Rows08192_09216 : List CellEndpoint := screenA114500Rows08192_08704++screenA114500Rows08704_09216
theorem screenA114500Block08192_09216 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08192 screenA114500Boundary09216 screenA114500Rows08192_09216 :=
  screenA114500Block08192_08704.append screenA114500Block08704_09216

def screenA114500Rows09216_10240 : List CellEndpoint := screenA114500Rows09216_09728++screenA114500Rows09728_10240
theorem screenA114500Block09216_10240 : GridCertificateBlock screenA114500Parameters screenA114500Boundary09216 screenA114500Boundary10240 screenA114500Rows09216_10240 :=
  screenA114500Block09216_09728.append screenA114500Block09728_10240

def screenA114500Rows08192_10240 : List CellEndpoint := screenA114500Rows08192_09216++screenA114500Rows09216_10240
theorem screenA114500Block08192_10240 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08192 screenA114500Boundary10240 screenA114500Rows08192_10240 :=
  screenA114500Block08192_09216.append screenA114500Block09216_10240

def screenA114500Rows10240_11264 : List CellEndpoint := screenA114500Rows10240_10752++screenA114500Rows10752_11264
theorem screenA114500Block10240_11264 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10240 screenA114500Boundary11264 screenA114500Rows10240_11264 :=
  screenA114500Block10240_10752.append screenA114500Block10752_11264

def screenA114500Rows11264_12288 : List CellEndpoint := screenA114500Rows11264_11776++screenA114500Rows11776_12288
theorem screenA114500Block11264_12288 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11264 screenA114500Boundary12288 screenA114500Rows11264_12288 :=
  screenA114500Block11264_11776.append screenA114500Block11776_12288

def screenA114500Rows10240_12288 : List CellEndpoint := screenA114500Rows10240_11264++screenA114500Rows11264_12288
theorem screenA114500Block10240_12288 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10240 screenA114500Boundary12288 screenA114500Rows10240_12288 :=
  screenA114500Block10240_11264.append screenA114500Block11264_12288

def screenA114500Rows08192_12288 : List CellEndpoint := screenA114500Rows08192_10240++screenA114500Rows10240_12288
theorem screenA114500Block08192_12288 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08192 screenA114500Boundary12288 screenA114500Rows08192_12288 :=
  screenA114500Block08192_10240.append screenA114500Block10240_12288

def screenA114500Rows12288_13312 : List CellEndpoint := screenA114500Rows12288_12800++screenA114500Rows12800_13312
theorem screenA114500Block12288_13312 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12288 screenA114500Boundary13312 screenA114500Rows12288_13312 :=
  screenA114500Block12288_12800.append screenA114500Block12800_13312

def screenA114500Rows13312_14336 : List CellEndpoint := screenA114500Rows13312_13824++screenA114500Rows13824_14336
theorem screenA114500Block13312_14336 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13312 screenA114500Boundary14336 screenA114500Rows13312_14336 :=
  screenA114500Block13312_13824.append screenA114500Block13824_14336

def screenA114500Rows12288_14336 : List CellEndpoint := screenA114500Rows12288_13312++screenA114500Rows13312_14336
theorem screenA114500Block12288_14336 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12288 screenA114500Boundary14336 screenA114500Rows12288_14336 :=
  screenA114500Block12288_13312.append screenA114500Block13312_14336

def screenA114500Rows14336_15360 : List CellEndpoint := screenA114500Rows14336_14848++screenA114500Rows14848_15360
theorem screenA114500Block14336_15360 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14336 screenA114500Boundary15360 screenA114500Rows14336_15360 :=
  screenA114500Block14336_14848.append screenA114500Block14848_15360

def screenA114500Rows15360_16384 : List CellEndpoint := screenA114500Rows15360_15872++screenA114500Rows15872_16384
theorem screenA114500Block15360_16384 : GridCertificateBlock screenA114500Parameters screenA114500Boundary15360 screenA114500Boundary16384 screenA114500Rows15360_16384 :=
  screenA114500Block15360_15872.append screenA114500Block15872_16384

def screenA114500Rows14336_16384 : List CellEndpoint := screenA114500Rows14336_15360++screenA114500Rows15360_16384
theorem screenA114500Block14336_16384 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14336 screenA114500Boundary16384 screenA114500Rows14336_16384 :=
  screenA114500Block14336_15360.append screenA114500Block15360_16384

def screenA114500Rows12288_16384 : List CellEndpoint := screenA114500Rows12288_14336++screenA114500Rows14336_16384
theorem screenA114500Block12288_16384 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12288 screenA114500Boundary16384 screenA114500Rows12288_16384 :=
  screenA114500Block12288_14336.append screenA114500Block14336_16384

def screenA114500Rows08192_16384 : List CellEndpoint := screenA114500Rows08192_12288++screenA114500Rows12288_16384
theorem screenA114500Block08192_16384 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08192 screenA114500Boundary16384 screenA114500Rows08192_16384 :=
  screenA114500Block08192_12288.append screenA114500Block12288_16384

def screenA114500Rows00000_16384 : List CellEndpoint := screenA114500Rows00000_08192++screenA114500Rows08192_16384
theorem screenA114500Block00000_16384 : GridCertificateBlock screenA114500Parameters screenA114500Boundary00000 screenA114500Boundary16384 screenA114500Rows00000_16384 :=
  screenA114500Block00000_08192.append screenA114500Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenA114500Length : screenA114500Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenA114500Block00000_16384 rfl rfl
theorem screenA114500Cells : checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 0 screenA114500Rows00000_16384 = true :=
  screenA114500Block00000_16384.quantiles
theorem screenA114500Meta : checkEndpointMeta 3604299091884330000 ⟨8000000,8000000⟩ 0 screenA114500Rows00000_16384 = true :=
  screenA114500Block00000_16384.metadata
theorem screenA114500Moments : screenA114500Parameters.cutBounds.Block 85000 23
    (fastRoundedRows 85000 23 0 screenA114500Rows00000_16384) MomentAccumulator.empty
    screenA114500Boundary00000.lowSuffix screenA114500Boundary16384.highPrefix MomentAccumulator.empty :=
  screenA114500Block00000_16384.moments

end V8.RealModel.ScreenGrid
