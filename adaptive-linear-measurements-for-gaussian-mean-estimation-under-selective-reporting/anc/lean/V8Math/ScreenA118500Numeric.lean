import V8Math.ScreenA118500Data00000
import V8Math.ScreenA118500Data00512
import V8Math.ScreenA118500Data01024
import V8Math.ScreenA118500Data01536
import V8Math.ScreenA118500Data02048
import V8Math.ScreenA118500Data02560
import V8Math.ScreenA118500Data03072
import V8Math.ScreenA118500Data03584
import V8Math.ScreenA118500Data04096
import V8Math.ScreenA118500Data04608
import V8Math.ScreenA118500Data05120
import V8Math.ScreenA118500Data05632
import V8Math.ScreenA118500Data06144
import V8Math.ScreenA118500Data06656
import V8Math.ScreenA118500Data07168
import V8Math.ScreenA118500Data07680
import V8Math.ScreenA118500Data08192
import V8Math.ScreenA118500Data08704
import V8Math.ScreenA118500Data09216
import V8Math.ScreenA118500Data09728
import V8Math.ScreenA118500Data10240
import V8Math.ScreenA118500Data10752
import V8Math.ScreenA118500Data11264
import V8Math.ScreenA118500Data11776
import V8Math.ScreenA118500Data12288
import V8Math.ScreenA118500Data12800
import V8Math.ScreenA118500Data13312
import V8Math.ScreenA118500Data13824
import V8Math.ScreenA118500Data14336
import V8Math.ScreenA118500Data14848
import V8Math.ScreenA118500Data15360
import V8Math.ScreenA118500Data15872

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA118500Rows00000_01024 : List CellEndpoint := screenA118500Rows00000_00512++screenA118500Rows00512_01024
theorem screenA118500Block00000_01024 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00000 screenA118500Boundary01024 screenA118500Rows00000_01024 :=
  screenA118500Block00000_00512.append screenA118500Block00512_01024

def screenA118500Rows01024_02048 : List CellEndpoint := screenA118500Rows01024_01536++screenA118500Rows01536_02048
theorem screenA118500Block01024_02048 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01024 screenA118500Boundary02048 screenA118500Rows01024_02048 :=
  screenA118500Block01024_01536.append screenA118500Block01536_02048

def screenA118500Rows00000_02048 : List CellEndpoint := screenA118500Rows00000_01024++screenA118500Rows01024_02048
theorem screenA118500Block00000_02048 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00000 screenA118500Boundary02048 screenA118500Rows00000_02048 :=
  screenA118500Block00000_01024.append screenA118500Block01024_02048

def screenA118500Rows02048_03072 : List CellEndpoint := screenA118500Rows02048_02560++screenA118500Rows02560_03072
theorem screenA118500Block02048_03072 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02048 screenA118500Boundary03072 screenA118500Rows02048_03072 :=
  screenA118500Block02048_02560.append screenA118500Block02560_03072

def screenA118500Rows03072_04096 : List CellEndpoint := screenA118500Rows03072_03584++screenA118500Rows03584_04096
theorem screenA118500Block03072_04096 : GridCertificateBlock screenA118500Parameters screenA118500Boundary03072 screenA118500Boundary04096 screenA118500Rows03072_04096 :=
  screenA118500Block03072_03584.append screenA118500Block03584_04096

def screenA118500Rows02048_04096 : List CellEndpoint := screenA118500Rows02048_03072++screenA118500Rows03072_04096
theorem screenA118500Block02048_04096 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02048 screenA118500Boundary04096 screenA118500Rows02048_04096 :=
  screenA118500Block02048_03072.append screenA118500Block03072_04096

def screenA118500Rows00000_04096 : List CellEndpoint := screenA118500Rows00000_02048++screenA118500Rows02048_04096
theorem screenA118500Block00000_04096 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00000 screenA118500Boundary04096 screenA118500Rows00000_04096 :=
  screenA118500Block00000_02048.append screenA118500Block02048_04096

def screenA118500Rows04096_05120 : List CellEndpoint := screenA118500Rows04096_04608++screenA118500Rows04608_05120
theorem screenA118500Block04096_05120 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04096 screenA118500Boundary05120 screenA118500Rows04096_05120 :=
  screenA118500Block04096_04608.append screenA118500Block04608_05120

def screenA118500Rows05120_06144 : List CellEndpoint := screenA118500Rows05120_05632++screenA118500Rows05632_06144
theorem screenA118500Block05120_06144 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05120 screenA118500Boundary06144 screenA118500Rows05120_06144 :=
  screenA118500Block05120_05632.append screenA118500Block05632_06144

def screenA118500Rows04096_06144 : List CellEndpoint := screenA118500Rows04096_05120++screenA118500Rows05120_06144
theorem screenA118500Block04096_06144 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04096 screenA118500Boundary06144 screenA118500Rows04096_06144 :=
  screenA118500Block04096_05120.append screenA118500Block05120_06144

def screenA118500Rows06144_07168 : List CellEndpoint := screenA118500Rows06144_06656++screenA118500Rows06656_07168
theorem screenA118500Block06144_07168 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06144 screenA118500Boundary07168 screenA118500Rows06144_07168 :=
  screenA118500Block06144_06656.append screenA118500Block06656_07168

def screenA118500Rows07168_08192 : List CellEndpoint := screenA118500Rows07168_07680++screenA118500Rows07680_08192
theorem screenA118500Block07168_08192 : GridCertificateBlock screenA118500Parameters screenA118500Boundary07168 screenA118500Boundary08192 screenA118500Rows07168_08192 :=
  screenA118500Block07168_07680.append screenA118500Block07680_08192

def screenA118500Rows06144_08192 : List CellEndpoint := screenA118500Rows06144_07168++screenA118500Rows07168_08192
theorem screenA118500Block06144_08192 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06144 screenA118500Boundary08192 screenA118500Rows06144_08192 :=
  screenA118500Block06144_07168.append screenA118500Block07168_08192

def screenA118500Rows04096_08192 : List CellEndpoint := screenA118500Rows04096_06144++screenA118500Rows06144_08192
theorem screenA118500Block04096_08192 : GridCertificateBlock screenA118500Parameters screenA118500Boundary04096 screenA118500Boundary08192 screenA118500Rows04096_08192 :=
  screenA118500Block04096_06144.append screenA118500Block06144_08192

def screenA118500Rows00000_08192 : List CellEndpoint := screenA118500Rows00000_04096++screenA118500Rows04096_08192
theorem screenA118500Block00000_08192 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00000 screenA118500Boundary08192 screenA118500Rows00000_08192 :=
  screenA118500Block00000_04096.append screenA118500Block04096_08192

def screenA118500Rows08192_09216 : List CellEndpoint := screenA118500Rows08192_08704++screenA118500Rows08704_09216
theorem screenA118500Block08192_09216 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08192 screenA118500Boundary09216 screenA118500Rows08192_09216 :=
  screenA118500Block08192_08704.append screenA118500Block08704_09216

def screenA118500Rows09216_10240 : List CellEndpoint := screenA118500Rows09216_09728++screenA118500Rows09728_10240
theorem screenA118500Block09216_10240 : GridCertificateBlock screenA118500Parameters screenA118500Boundary09216 screenA118500Boundary10240 screenA118500Rows09216_10240 :=
  screenA118500Block09216_09728.append screenA118500Block09728_10240

def screenA118500Rows08192_10240 : List CellEndpoint := screenA118500Rows08192_09216++screenA118500Rows09216_10240
theorem screenA118500Block08192_10240 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08192 screenA118500Boundary10240 screenA118500Rows08192_10240 :=
  screenA118500Block08192_09216.append screenA118500Block09216_10240

def screenA118500Rows10240_11264 : List CellEndpoint := screenA118500Rows10240_10752++screenA118500Rows10752_11264
theorem screenA118500Block10240_11264 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10240 screenA118500Boundary11264 screenA118500Rows10240_11264 :=
  screenA118500Block10240_10752.append screenA118500Block10752_11264

def screenA118500Rows11264_12288 : List CellEndpoint := screenA118500Rows11264_11776++screenA118500Rows11776_12288
theorem screenA118500Block11264_12288 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11264 screenA118500Boundary12288 screenA118500Rows11264_12288 :=
  screenA118500Block11264_11776.append screenA118500Block11776_12288

def screenA118500Rows10240_12288 : List CellEndpoint := screenA118500Rows10240_11264++screenA118500Rows11264_12288
theorem screenA118500Block10240_12288 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10240 screenA118500Boundary12288 screenA118500Rows10240_12288 :=
  screenA118500Block10240_11264.append screenA118500Block11264_12288

def screenA118500Rows08192_12288 : List CellEndpoint := screenA118500Rows08192_10240++screenA118500Rows10240_12288
theorem screenA118500Block08192_12288 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08192 screenA118500Boundary12288 screenA118500Rows08192_12288 :=
  screenA118500Block08192_10240.append screenA118500Block10240_12288

def screenA118500Rows12288_13312 : List CellEndpoint := screenA118500Rows12288_12800++screenA118500Rows12800_13312
theorem screenA118500Block12288_13312 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12288 screenA118500Boundary13312 screenA118500Rows12288_13312 :=
  screenA118500Block12288_12800.append screenA118500Block12800_13312

def screenA118500Rows13312_14336 : List CellEndpoint := screenA118500Rows13312_13824++screenA118500Rows13824_14336
theorem screenA118500Block13312_14336 : GridCertificateBlock screenA118500Parameters screenA118500Boundary13312 screenA118500Boundary14336 screenA118500Rows13312_14336 :=
  screenA118500Block13312_13824.append screenA118500Block13824_14336

def screenA118500Rows12288_14336 : List CellEndpoint := screenA118500Rows12288_13312++screenA118500Rows13312_14336
theorem screenA118500Block12288_14336 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12288 screenA118500Boundary14336 screenA118500Rows12288_14336 :=
  screenA118500Block12288_13312.append screenA118500Block13312_14336

def screenA118500Rows14336_15360 : List CellEndpoint := screenA118500Rows14336_14848++screenA118500Rows14848_15360
theorem screenA118500Block14336_15360 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14336 screenA118500Boundary15360 screenA118500Rows14336_15360 :=
  screenA118500Block14336_14848.append screenA118500Block14848_15360

def screenA118500Rows15360_16384 : List CellEndpoint := screenA118500Rows15360_15872++screenA118500Rows15872_16384
theorem screenA118500Block15360_16384 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15360 screenA118500Boundary16384 screenA118500Rows15360_16384 :=
  screenA118500Block15360_15872.append screenA118500Block15872_16384

def screenA118500Rows14336_16384 : List CellEndpoint := screenA118500Rows14336_15360++screenA118500Rows15360_16384
theorem screenA118500Block14336_16384 : GridCertificateBlock screenA118500Parameters screenA118500Boundary14336 screenA118500Boundary16384 screenA118500Rows14336_16384 :=
  screenA118500Block14336_15360.append screenA118500Block15360_16384

def screenA118500Rows12288_16384 : List CellEndpoint := screenA118500Rows12288_14336++screenA118500Rows14336_16384
theorem screenA118500Block12288_16384 : GridCertificateBlock screenA118500Parameters screenA118500Boundary12288 screenA118500Boundary16384 screenA118500Rows12288_16384 :=
  screenA118500Block12288_14336.append screenA118500Block14336_16384

def screenA118500Rows08192_16384 : List CellEndpoint := screenA118500Rows08192_12288++screenA118500Rows12288_16384
theorem screenA118500Block08192_16384 : GridCertificateBlock screenA118500Parameters screenA118500Boundary08192 screenA118500Boundary16384 screenA118500Rows08192_16384 :=
  screenA118500Block08192_12288.append screenA118500Block12288_16384

def screenA118500Rows00000_16384 : List CellEndpoint := screenA118500Rows00000_08192++screenA118500Rows08192_16384
theorem screenA118500Block00000_16384 : GridCertificateBlock screenA118500Parameters screenA118500Boundary00000 screenA118500Boundary16384 screenA118500Rows00000_16384 :=
  screenA118500Block00000_08192.append screenA118500Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenA118500Length : screenA118500Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenA118500Block00000_16384 rfl rfl
theorem screenA118500Cells : checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 0 screenA118500Rows00000_16384 = true :=
  screenA118500Block00000_16384.quantiles
theorem screenA118500Meta : checkEndpointMeta 3586207646414680000 ⟨8000000,8000000⟩ 0 screenA118500Rows00000_16384 = true :=
  screenA118500Block00000_16384.metadata
theorem screenA118500Moments : screenA118500Parameters.cutBounds.Block 88000 23
    (fastRoundedRows 88000 23 0 screenA118500Rows00000_16384) MomentAccumulator.empty
    screenA118500Boundary00000.lowSuffix screenA118500Boundary16384.highPrefix MomentAccumulator.empty :=
  screenA118500Block00000_16384.moments

end V8.RealModel.ScreenGrid
