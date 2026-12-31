import V8Math.ScreenA106600Data00000
import V8Math.ScreenA106600Data00512
import V8Math.ScreenA106600Data01024
import V8Math.ScreenA106600Data01536
import V8Math.ScreenA106600Data02048
import V8Math.ScreenA106600Data02560
import V8Math.ScreenA106600Data03072
import V8Math.ScreenA106600Data03584
import V8Math.ScreenA106600Data04096
import V8Math.ScreenA106600Data04608
import V8Math.ScreenA106600Data05120
import V8Math.ScreenA106600Data05632
import V8Math.ScreenA106600Data06144
import V8Math.ScreenA106600Data06656
import V8Math.ScreenA106600Data07168
import V8Math.ScreenA106600Data07680
import V8Math.ScreenA106600Data08192
import V8Math.ScreenA106600Data08704
import V8Math.ScreenA106600Data09216
import V8Math.ScreenA106600Data09728
import V8Math.ScreenA106600Data10240
import V8Math.ScreenA106600Data10752
import V8Math.ScreenA106600Data11264
import V8Math.ScreenA106600Data11776
import V8Math.ScreenA106600Data12288
import V8Math.ScreenA106600Data12800
import V8Math.ScreenA106600Data13312
import V8Math.ScreenA106600Data13824
import V8Math.ScreenA106600Data14336
import V8Math.ScreenA106600Data14848
import V8Math.ScreenA106600Data15360
import V8Math.ScreenA106600Data15872

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA106600Rows00000_01024 : List CellEndpoint := screenA106600Rows00000_00512++screenA106600Rows00512_01024
theorem screenA106600Block00000_01024 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00000 screenA106600Boundary01024 screenA106600Rows00000_01024 :=
  screenA106600Block00000_00512.append screenA106600Block00512_01024

def screenA106600Rows01024_02048 : List CellEndpoint := screenA106600Rows01024_01536++screenA106600Rows01536_02048
theorem screenA106600Block01024_02048 : GridCertificateBlock screenA106600Parameters screenA106600Boundary01024 screenA106600Boundary02048 screenA106600Rows01024_02048 :=
  screenA106600Block01024_01536.append screenA106600Block01536_02048

def screenA106600Rows00000_02048 : List CellEndpoint := screenA106600Rows00000_01024++screenA106600Rows01024_02048
theorem screenA106600Block00000_02048 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00000 screenA106600Boundary02048 screenA106600Rows00000_02048 :=
  screenA106600Block00000_01024.append screenA106600Block01024_02048

def screenA106600Rows02048_03072 : List CellEndpoint := screenA106600Rows02048_02560++screenA106600Rows02560_03072
theorem screenA106600Block02048_03072 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02048 screenA106600Boundary03072 screenA106600Rows02048_03072 :=
  screenA106600Block02048_02560.append screenA106600Block02560_03072

def screenA106600Rows03072_04096 : List CellEndpoint := screenA106600Rows03072_03584++screenA106600Rows03584_04096
theorem screenA106600Block03072_04096 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03072 screenA106600Boundary04096 screenA106600Rows03072_04096 :=
  screenA106600Block03072_03584.append screenA106600Block03584_04096

def screenA106600Rows02048_04096 : List CellEndpoint := screenA106600Rows02048_03072++screenA106600Rows03072_04096
theorem screenA106600Block02048_04096 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02048 screenA106600Boundary04096 screenA106600Rows02048_04096 :=
  screenA106600Block02048_03072.append screenA106600Block03072_04096

def screenA106600Rows00000_04096 : List CellEndpoint := screenA106600Rows00000_02048++screenA106600Rows02048_04096
theorem screenA106600Block00000_04096 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00000 screenA106600Boundary04096 screenA106600Rows00000_04096 :=
  screenA106600Block00000_02048.append screenA106600Block02048_04096

def screenA106600Rows04096_05120 : List CellEndpoint := screenA106600Rows04096_04608++screenA106600Rows04608_05120
theorem screenA106600Block04096_05120 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04096 screenA106600Boundary05120 screenA106600Rows04096_05120 :=
  screenA106600Block04096_04608.append screenA106600Block04608_05120

def screenA106600Rows05120_06144 : List CellEndpoint := screenA106600Rows05120_05632++screenA106600Rows05632_06144
theorem screenA106600Block05120_06144 : GridCertificateBlock screenA106600Parameters screenA106600Boundary05120 screenA106600Boundary06144 screenA106600Rows05120_06144 :=
  screenA106600Block05120_05632.append screenA106600Block05632_06144

def screenA106600Rows04096_06144 : List CellEndpoint := screenA106600Rows04096_05120++screenA106600Rows05120_06144
theorem screenA106600Block04096_06144 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04096 screenA106600Boundary06144 screenA106600Rows04096_06144 :=
  screenA106600Block04096_05120.append screenA106600Block05120_06144

def screenA106600Rows06144_07168 : List CellEndpoint := screenA106600Rows06144_06656++screenA106600Rows06656_07168
theorem screenA106600Block06144_07168 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06144 screenA106600Boundary07168 screenA106600Rows06144_07168 :=
  screenA106600Block06144_06656.append screenA106600Block06656_07168

def screenA106600Rows07168_08192 : List CellEndpoint := screenA106600Rows07168_07680++screenA106600Rows07680_08192
theorem screenA106600Block07168_08192 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07168 screenA106600Boundary08192 screenA106600Rows07168_08192 :=
  screenA106600Block07168_07680.append screenA106600Block07680_08192

def screenA106600Rows06144_08192 : List CellEndpoint := screenA106600Rows06144_07168++screenA106600Rows07168_08192
theorem screenA106600Block06144_08192 : GridCertificateBlock screenA106600Parameters screenA106600Boundary06144 screenA106600Boundary08192 screenA106600Rows06144_08192 :=
  screenA106600Block06144_07168.append screenA106600Block07168_08192

def screenA106600Rows04096_08192 : List CellEndpoint := screenA106600Rows04096_06144++screenA106600Rows06144_08192
theorem screenA106600Block04096_08192 : GridCertificateBlock screenA106600Parameters screenA106600Boundary04096 screenA106600Boundary08192 screenA106600Rows04096_08192 :=
  screenA106600Block04096_06144.append screenA106600Block06144_08192

def screenA106600Rows00000_08192 : List CellEndpoint := screenA106600Rows00000_04096++screenA106600Rows04096_08192
theorem screenA106600Block00000_08192 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00000 screenA106600Boundary08192 screenA106600Rows00000_08192 :=
  screenA106600Block00000_04096.append screenA106600Block04096_08192

def screenA106600Rows08192_09216 : List CellEndpoint := screenA106600Rows08192_08704++screenA106600Rows08704_09216
theorem screenA106600Block08192_09216 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08192 screenA106600Boundary09216 screenA106600Rows08192_09216 :=
  screenA106600Block08192_08704.append screenA106600Block08704_09216

def screenA106600Rows09216_10240 : List CellEndpoint := screenA106600Rows09216_09728++screenA106600Rows09728_10240
theorem screenA106600Block09216_10240 : GridCertificateBlock screenA106600Parameters screenA106600Boundary09216 screenA106600Boundary10240 screenA106600Rows09216_10240 :=
  screenA106600Block09216_09728.append screenA106600Block09728_10240

def screenA106600Rows08192_10240 : List CellEndpoint := screenA106600Rows08192_09216++screenA106600Rows09216_10240
theorem screenA106600Block08192_10240 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08192 screenA106600Boundary10240 screenA106600Rows08192_10240 :=
  screenA106600Block08192_09216.append screenA106600Block09216_10240

def screenA106600Rows10240_11264 : List CellEndpoint := screenA106600Rows10240_10752++screenA106600Rows10752_11264
theorem screenA106600Block10240_11264 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10240 screenA106600Boundary11264 screenA106600Rows10240_11264 :=
  screenA106600Block10240_10752.append screenA106600Block10752_11264

def screenA106600Rows11264_12288 : List CellEndpoint := screenA106600Rows11264_11776++screenA106600Rows11776_12288
theorem screenA106600Block11264_12288 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11264 screenA106600Boundary12288 screenA106600Rows11264_12288 :=
  screenA106600Block11264_11776.append screenA106600Block11776_12288

def screenA106600Rows10240_12288 : List CellEndpoint := screenA106600Rows10240_11264++screenA106600Rows11264_12288
theorem screenA106600Block10240_12288 : GridCertificateBlock screenA106600Parameters screenA106600Boundary10240 screenA106600Boundary12288 screenA106600Rows10240_12288 :=
  screenA106600Block10240_11264.append screenA106600Block11264_12288

def screenA106600Rows08192_12288 : List CellEndpoint := screenA106600Rows08192_10240++screenA106600Rows10240_12288
theorem screenA106600Block08192_12288 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08192 screenA106600Boundary12288 screenA106600Rows08192_12288 :=
  screenA106600Block08192_10240.append screenA106600Block10240_12288

def screenA106600Rows12288_13312 : List CellEndpoint := screenA106600Rows12288_12800++screenA106600Rows12800_13312
theorem screenA106600Block12288_13312 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12288 screenA106600Boundary13312 screenA106600Rows12288_13312 :=
  screenA106600Block12288_12800.append screenA106600Block12800_13312

def screenA106600Rows13312_14336 : List CellEndpoint := screenA106600Rows13312_13824++screenA106600Rows13824_14336
theorem screenA106600Block13312_14336 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13312 screenA106600Boundary14336 screenA106600Rows13312_14336 :=
  screenA106600Block13312_13824.append screenA106600Block13824_14336

def screenA106600Rows12288_14336 : List CellEndpoint := screenA106600Rows12288_13312++screenA106600Rows13312_14336
theorem screenA106600Block12288_14336 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12288 screenA106600Boundary14336 screenA106600Rows12288_14336 :=
  screenA106600Block12288_13312.append screenA106600Block13312_14336

def screenA106600Rows14336_15360 : List CellEndpoint := screenA106600Rows14336_14848++screenA106600Rows14848_15360
theorem screenA106600Block14336_15360 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14336 screenA106600Boundary15360 screenA106600Rows14336_15360 :=
  screenA106600Block14336_14848.append screenA106600Block14848_15360

def screenA106600Rows15360_16384 : List CellEndpoint := screenA106600Rows15360_15872++screenA106600Rows15872_16384
theorem screenA106600Block15360_16384 : GridCertificateBlock screenA106600Parameters screenA106600Boundary15360 screenA106600Boundary16384 screenA106600Rows15360_16384 :=
  screenA106600Block15360_15872.append screenA106600Block15872_16384

def screenA106600Rows14336_16384 : List CellEndpoint := screenA106600Rows14336_15360++screenA106600Rows15360_16384
theorem screenA106600Block14336_16384 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14336 screenA106600Boundary16384 screenA106600Rows14336_16384 :=
  screenA106600Block14336_15360.append screenA106600Block15360_16384

def screenA106600Rows12288_16384 : List CellEndpoint := screenA106600Rows12288_14336++screenA106600Rows14336_16384
theorem screenA106600Block12288_16384 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12288 screenA106600Boundary16384 screenA106600Rows12288_16384 :=
  screenA106600Block12288_14336.append screenA106600Block14336_16384

def screenA106600Rows08192_16384 : List CellEndpoint := screenA106600Rows08192_12288++screenA106600Rows12288_16384
theorem screenA106600Block08192_16384 : GridCertificateBlock screenA106600Parameters screenA106600Boundary08192 screenA106600Boundary16384 screenA106600Rows08192_16384 :=
  screenA106600Block08192_12288.append screenA106600Block12288_16384

def screenA106600Rows00000_16384 : List CellEndpoint := screenA106600Rows00000_08192++screenA106600Rows08192_16384
theorem screenA106600Block00000_16384 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00000 screenA106600Boundary16384 screenA106600Rows00000_16384 :=
  screenA106600Block00000_08192.append screenA106600Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenA106600Length : screenA106600Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenA106600Block00000_16384 rfl rfl
theorem screenA106600Cells : checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 0 screenA106600Rows00000_16384 = true :=
  screenA106600Block00000_16384.quantiles
theorem screenA106600Meta : checkEndpointMeta 3643767432267970000 ⟨8000000,8000000⟩ 0 screenA106600Rows00000_16384 = true :=
  screenA106600Block00000_16384.metadata
theorem screenA106600Moments : screenA106600Parameters.cutBounds.Block 79000 23
    (fastRoundedRows 79000 23 0 screenA106600Rows00000_16384) MomentAccumulator.empty
    screenA106600Boundary00000.lowSuffix screenA106600Boundary16384.highPrefix MomentAccumulator.empty :=
  screenA106600Block00000_16384.moments

end V8.RealModel.ScreenGrid
