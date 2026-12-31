import V8Math.ScreenA387000Data00000
import V8Math.ScreenA387000Data00512
import V8Math.ScreenA387000Data01024
import V8Math.ScreenA387000Data01536
import V8Math.ScreenA387000Data02048
import V8Math.ScreenA387000Data02560
import V8Math.ScreenA387000Data03072
import V8Math.ScreenA387000Data03584
import V8Math.ScreenA387000Data04096
import V8Math.ScreenA387000Data04608
import V8Math.ScreenA387000Data05120
import V8Math.ScreenA387000Data05632
import V8Math.ScreenA387000Data06144
import V8Math.ScreenA387000Data06656
import V8Math.ScreenA387000Data07168
import V8Math.ScreenA387000Data07680
import V8Math.ScreenA387000Data08192
import V8Math.ScreenA387000Data08704
import V8Math.ScreenA387000Data09216
import V8Math.ScreenA387000Data09728
import V8Math.ScreenA387000Data10240
import V8Math.ScreenA387000Data10752
import V8Math.ScreenA387000Data11264
import V8Math.ScreenA387000Data11776
import V8Math.ScreenA387000Data12288
import V8Math.ScreenA387000Data12800
import V8Math.ScreenA387000Data13312
import V8Math.ScreenA387000Data13824
import V8Math.ScreenA387000Data14336
import V8Math.ScreenA387000Data14848
import V8Math.ScreenA387000Data15360
import V8Math.ScreenA387000Data15872

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA387000Rows00000_01024 : List CellEndpoint := screenA387000Rows00000_00512++screenA387000Rows00512_01024
theorem screenA387000Block00000_01024 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00000 screenA387000Boundary01024 screenA387000Rows00000_01024 :=
  screenA387000Block00000_00512.append screenA387000Block00512_01024

def screenA387000Rows01024_02048 : List CellEndpoint := screenA387000Rows01024_01536++screenA387000Rows01536_02048
theorem screenA387000Block01024_02048 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01024 screenA387000Boundary02048 screenA387000Rows01024_02048 :=
  screenA387000Block01024_01536.append screenA387000Block01536_02048

def screenA387000Rows00000_02048 : List CellEndpoint := screenA387000Rows00000_01024++screenA387000Rows01024_02048
theorem screenA387000Block00000_02048 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00000 screenA387000Boundary02048 screenA387000Rows00000_02048 :=
  screenA387000Block00000_01024.append screenA387000Block01024_02048

def screenA387000Rows02048_03072 : List CellEndpoint := screenA387000Rows02048_02560++screenA387000Rows02560_03072
theorem screenA387000Block02048_03072 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02048 screenA387000Boundary03072 screenA387000Rows02048_03072 :=
  screenA387000Block02048_02560.append screenA387000Block02560_03072

def screenA387000Rows03072_04096 : List CellEndpoint := screenA387000Rows03072_03584++screenA387000Rows03584_04096
theorem screenA387000Block03072_04096 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03072 screenA387000Boundary04096 screenA387000Rows03072_04096 :=
  screenA387000Block03072_03584.append screenA387000Block03584_04096

def screenA387000Rows02048_04096 : List CellEndpoint := screenA387000Rows02048_03072++screenA387000Rows03072_04096
theorem screenA387000Block02048_04096 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02048 screenA387000Boundary04096 screenA387000Rows02048_04096 :=
  screenA387000Block02048_03072.append screenA387000Block03072_04096

def screenA387000Rows00000_04096 : List CellEndpoint := screenA387000Rows00000_02048++screenA387000Rows02048_04096
theorem screenA387000Block00000_04096 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00000 screenA387000Boundary04096 screenA387000Rows00000_04096 :=
  screenA387000Block00000_02048.append screenA387000Block02048_04096

def screenA387000Rows04096_05120 : List CellEndpoint := screenA387000Rows04096_04608++screenA387000Rows04608_05120
theorem screenA387000Block04096_05120 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04096 screenA387000Boundary05120 screenA387000Rows04096_05120 :=
  screenA387000Block04096_04608.append screenA387000Block04608_05120

def screenA387000Rows05120_06144 : List CellEndpoint := screenA387000Rows05120_05632++screenA387000Rows05632_06144
theorem screenA387000Block05120_06144 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05120 screenA387000Boundary06144 screenA387000Rows05120_06144 :=
  screenA387000Block05120_05632.append screenA387000Block05632_06144

def screenA387000Rows04096_06144 : List CellEndpoint := screenA387000Rows04096_05120++screenA387000Rows05120_06144
theorem screenA387000Block04096_06144 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04096 screenA387000Boundary06144 screenA387000Rows04096_06144 :=
  screenA387000Block04096_05120.append screenA387000Block05120_06144

def screenA387000Rows06144_07168 : List CellEndpoint := screenA387000Rows06144_06656++screenA387000Rows06656_07168
theorem screenA387000Block06144_07168 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06144 screenA387000Boundary07168 screenA387000Rows06144_07168 :=
  screenA387000Block06144_06656.append screenA387000Block06656_07168

def screenA387000Rows07168_08192 : List CellEndpoint := screenA387000Rows07168_07680++screenA387000Rows07680_08192
theorem screenA387000Block07168_08192 : GridCertificateBlock screenA387000Parameters screenA387000Boundary07168 screenA387000Boundary08192 screenA387000Rows07168_08192 :=
  screenA387000Block07168_07680.append screenA387000Block07680_08192

def screenA387000Rows06144_08192 : List CellEndpoint := screenA387000Rows06144_07168++screenA387000Rows07168_08192
theorem screenA387000Block06144_08192 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06144 screenA387000Boundary08192 screenA387000Rows06144_08192 :=
  screenA387000Block06144_07168.append screenA387000Block07168_08192

def screenA387000Rows04096_08192 : List CellEndpoint := screenA387000Rows04096_06144++screenA387000Rows06144_08192
theorem screenA387000Block04096_08192 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04096 screenA387000Boundary08192 screenA387000Rows04096_08192 :=
  screenA387000Block04096_06144.append screenA387000Block06144_08192

def screenA387000Rows00000_08192 : List CellEndpoint := screenA387000Rows00000_04096++screenA387000Rows04096_08192
theorem screenA387000Block00000_08192 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00000 screenA387000Boundary08192 screenA387000Rows00000_08192 :=
  screenA387000Block00000_04096.append screenA387000Block04096_08192

def screenA387000Rows08192_09216 : List CellEndpoint := screenA387000Rows08192_08704++screenA387000Rows08704_09216
theorem screenA387000Block08192_09216 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08192 screenA387000Boundary09216 screenA387000Rows08192_09216 :=
  screenA387000Block08192_08704.append screenA387000Block08704_09216

def screenA387000Rows09216_10240 : List CellEndpoint := screenA387000Rows09216_09728++screenA387000Rows09728_10240
theorem screenA387000Block09216_10240 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09216 screenA387000Boundary10240 screenA387000Rows09216_10240 :=
  screenA387000Block09216_09728.append screenA387000Block09728_10240

def screenA387000Rows08192_10240 : List CellEndpoint := screenA387000Rows08192_09216++screenA387000Rows09216_10240
theorem screenA387000Block08192_10240 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08192 screenA387000Boundary10240 screenA387000Rows08192_10240 :=
  screenA387000Block08192_09216.append screenA387000Block09216_10240

def screenA387000Rows10240_11264 : List CellEndpoint := screenA387000Rows10240_10752++screenA387000Rows10752_11264
theorem screenA387000Block10240_11264 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10240 screenA387000Boundary11264 screenA387000Rows10240_11264 :=
  screenA387000Block10240_10752.append screenA387000Block10752_11264

def screenA387000Rows11264_12288 : List CellEndpoint := screenA387000Rows11264_11776++screenA387000Rows11776_12288
theorem screenA387000Block11264_12288 : GridCertificateBlock screenA387000Parameters screenA387000Boundary11264 screenA387000Boundary12288 screenA387000Rows11264_12288 :=
  screenA387000Block11264_11776.append screenA387000Block11776_12288

def screenA387000Rows10240_12288 : List CellEndpoint := screenA387000Rows10240_11264++screenA387000Rows11264_12288
theorem screenA387000Block10240_12288 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10240 screenA387000Boundary12288 screenA387000Rows10240_12288 :=
  screenA387000Block10240_11264.append screenA387000Block11264_12288

def screenA387000Rows08192_12288 : List CellEndpoint := screenA387000Rows08192_10240++screenA387000Rows10240_12288
theorem screenA387000Block08192_12288 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08192 screenA387000Boundary12288 screenA387000Rows08192_12288 :=
  screenA387000Block08192_10240.append screenA387000Block10240_12288

def screenA387000Rows12288_13312 : List CellEndpoint := screenA387000Rows12288_12800++screenA387000Rows12800_13312
theorem screenA387000Block12288_13312 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12288 screenA387000Boundary13312 screenA387000Rows12288_13312 :=
  screenA387000Block12288_12800.append screenA387000Block12800_13312

def screenA387000Rows13312_14336 : List CellEndpoint := screenA387000Rows13312_13824++screenA387000Rows13824_14336
theorem screenA387000Block13312_14336 : GridCertificateBlock screenA387000Parameters screenA387000Boundary13312 screenA387000Boundary14336 screenA387000Rows13312_14336 :=
  screenA387000Block13312_13824.append screenA387000Block13824_14336

def screenA387000Rows12288_14336 : List CellEndpoint := screenA387000Rows12288_13312++screenA387000Rows13312_14336
theorem screenA387000Block12288_14336 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12288 screenA387000Boundary14336 screenA387000Rows12288_14336 :=
  screenA387000Block12288_13312.append screenA387000Block13312_14336

def screenA387000Rows14336_15360 : List CellEndpoint := screenA387000Rows14336_14848++screenA387000Rows14848_15360
theorem screenA387000Block14336_15360 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14336 screenA387000Boundary15360 screenA387000Rows14336_15360 :=
  screenA387000Block14336_14848.append screenA387000Block14848_15360

def screenA387000Rows15360_16384 : List CellEndpoint := screenA387000Rows15360_15872++screenA387000Rows15872_16384
theorem screenA387000Block15360_16384 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15360 screenA387000Boundary16384 screenA387000Rows15360_16384 :=
  screenA387000Block15360_15872.append screenA387000Block15872_16384

def screenA387000Rows14336_16384 : List CellEndpoint := screenA387000Rows14336_15360++screenA387000Rows15360_16384
theorem screenA387000Block14336_16384 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14336 screenA387000Boundary16384 screenA387000Rows14336_16384 :=
  screenA387000Block14336_15360.append screenA387000Block15360_16384

def screenA387000Rows12288_16384 : List CellEndpoint := screenA387000Rows12288_14336++screenA387000Rows14336_16384
theorem screenA387000Block12288_16384 : GridCertificateBlock screenA387000Parameters screenA387000Boundary12288 screenA387000Boundary16384 screenA387000Rows12288_16384 :=
  screenA387000Block12288_14336.append screenA387000Block14336_16384

def screenA387000Rows08192_16384 : List CellEndpoint := screenA387000Rows08192_12288++screenA387000Rows12288_16384
theorem screenA387000Block08192_16384 : GridCertificateBlock screenA387000Parameters screenA387000Boundary08192 screenA387000Boundary16384 screenA387000Rows08192_16384 :=
  screenA387000Block08192_12288.append screenA387000Block12288_16384

def screenA387000Rows00000_16384 : List CellEndpoint := screenA387000Rows00000_08192++screenA387000Rows08192_16384
theorem screenA387000Block00000_16384 : GridCertificateBlock screenA387000Parameters screenA387000Boundary00000 screenA387000Boundary16384 screenA387000Rows00000_16384 :=
  screenA387000Block00000_08192.append screenA387000Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenA387000Length : screenA387000Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenA387000Block00000_16384 rfl rfl
theorem screenA387000Cells : checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 0 screenA387000Rows00000_16384 = true :=
  screenA387000Block00000_16384.quantiles
theorem screenA387000Meta : checkEndpointMeta 3236564962901830000 ⟨8000000,8000000⟩ 0 screenA387000Rows00000_16384 = true :=
  screenA387000Block00000_16384.metadata
theorem screenA387000Moments : screenA387000Parameters.cutBounds.Block 310000 27
    (fastRoundedRows 310000 27 0 screenA387000Rows00000_16384) MomentAccumulator.empty
    screenA387000Boundary00000.lowSuffix screenA387000Boundary16384.highPrefix MomentAccumulator.empty :=
  screenA387000Block00000_16384.moments

end V8.RealModel.ScreenGrid
