import V8Math.ScreenA606900Data00000
import V8Math.ScreenA606900Data00512
import V8Math.ScreenA606900Data01024
import V8Math.ScreenA606900Data01536
import V8Math.ScreenA606900Data02048
import V8Math.ScreenA606900Data02560
import V8Math.ScreenA606900Data03072
import V8Math.ScreenA606900Data03584
import V8Math.ScreenA606900Data04096
import V8Math.ScreenA606900Data04608
import V8Math.ScreenA606900Data05120
import V8Math.ScreenA606900Data05632
import V8Math.ScreenA606900Data06144
import V8Math.ScreenA606900Data06656
import V8Math.ScreenA606900Data07168
import V8Math.ScreenA606900Data07680
import V8Math.ScreenA606900Data08192
import V8Math.ScreenA606900Data08704
import V8Math.ScreenA606900Data09216
import V8Math.ScreenA606900Data09728
import V8Math.ScreenA606900Data10240
import V8Math.ScreenA606900Data10752
import V8Math.ScreenA606900Data11264
import V8Math.ScreenA606900Data11776
import V8Math.ScreenA606900Data12288
import V8Math.ScreenA606900Data12800
import V8Math.ScreenA606900Data13312
import V8Math.ScreenA606900Data13824
import V8Math.ScreenA606900Data14336
import V8Math.ScreenA606900Data14848
import V8Math.ScreenA606900Data15360
import V8Math.ScreenA606900Data15872

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA606900Rows00000_01024 : List CellEndpoint := screenA606900Rows00000_00512++screenA606900Rows00512_01024
theorem screenA606900Block00000_01024 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00000 screenA606900Boundary01024 screenA606900Rows00000_01024 :=
  screenA606900Block00000_00512.append screenA606900Block00512_01024

def screenA606900Rows01024_02048 : List CellEndpoint := screenA606900Rows01024_01536++screenA606900Rows01536_02048
theorem screenA606900Block01024_02048 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01024 screenA606900Boundary02048 screenA606900Rows01024_02048 :=
  screenA606900Block01024_01536.append screenA606900Block01536_02048

def screenA606900Rows00000_02048 : List CellEndpoint := screenA606900Rows00000_01024++screenA606900Rows01024_02048
theorem screenA606900Block00000_02048 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00000 screenA606900Boundary02048 screenA606900Rows00000_02048 :=
  screenA606900Block00000_01024.append screenA606900Block01024_02048

def screenA606900Rows02048_03072 : List CellEndpoint := screenA606900Rows02048_02560++screenA606900Rows02560_03072
theorem screenA606900Block02048_03072 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02048 screenA606900Boundary03072 screenA606900Rows02048_03072 :=
  screenA606900Block02048_02560.append screenA606900Block02560_03072

def screenA606900Rows03072_04096 : List CellEndpoint := screenA606900Rows03072_03584++screenA606900Rows03584_04096
theorem screenA606900Block03072_04096 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03072 screenA606900Boundary04096 screenA606900Rows03072_04096 :=
  screenA606900Block03072_03584.append screenA606900Block03584_04096

def screenA606900Rows02048_04096 : List CellEndpoint := screenA606900Rows02048_03072++screenA606900Rows03072_04096
theorem screenA606900Block02048_04096 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02048 screenA606900Boundary04096 screenA606900Rows02048_04096 :=
  screenA606900Block02048_03072.append screenA606900Block03072_04096

def screenA606900Rows00000_04096 : List CellEndpoint := screenA606900Rows00000_02048++screenA606900Rows02048_04096
theorem screenA606900Block00000_04096 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00000 screenA606900Boundary04096 screenA606900Rows00000_04096 :=
  screenA606900Block00000_02048.append screenA606900Block02048_04096

def screenA606900Rows04096_05120 : List CellEndpoint := screenA606900Rows04096_04608++screenA606900Rows04608_05120
theorem screenA606900Block04096_05120 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04096 screenA606900Boundary05120 screenA606900Rows04096_05120 :=
  screenA606900Block04096_04608.append screenA606900Block04608_05120

def screenA606900Rows05120_06144 : List CellEndpoint := screenA606900Rows05120_05632++screenA606900Rows05632_06144
theorem screenA606900Block05120_06144 : GridCertificateBlock screenA606900Parameters screenA606900Boundary05120 screenA606900Boundary06144 screenA606900Rows05120_06144 :=
  screenA606900Block05120_05632.append screenA606900Block05632_06144

def screenA606900Rows04096_06144 : List CellEndpoint := screenA606900Rows04096_05120++screenA606900Rows05120_06144
theorem screenA606900Block04096_06144 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04096 screenA606900Boundary06144 screenA606900Rows04096_06144 :=
  screenA606900Block04096_05120.append screenA606900Block05120_06144

def screenA606900Rows06144_07168 : List CellEndpoint := screenA606900Rows06144_06656++screenA606900Rows06656_07168
theorem screenA606900Block06144_07168 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06144 screenA606900Boundary07168 screenA606900Rows06144_07168 :=
  screenA606900Block06144_06656.append screenA606900Block06656_07168

def screenA606900Rows07168_08192 : List CellEndpoint := screenA606900Rows07168_07680++screenA606900Rows07680_08192
theorem screenA606900Block07168_08192 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07168 screenA606900Boundary08192 screenA606900Rows07168_08192 :=
  screenA606900Block07168_07680.append screenA606900Block07680_08192

def screenA606900Rows06144_08192 : List CellEndpoint := screenA606900Rows06144_07168++screenA606900Rows07168_08192
theorem screenA606900Block06144_08192 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06144 screenA606900Boundary08192 screenA606900Rows06144_08192 :=
  screenA606900Block06144_07168.append screenA606900Block07168_08192

def screenA606900Rows04096_08192 : List CellEndpoint := screenA606900Rows04096_06144++screenA606900Rows06144_08192
theorem screenA606900Block04096_08192 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04096 screenA606900Boundary08192 screenA606900Rows04096_08192 :=
  screenA606900Block04096_06144.append screenA606900Block06144_08192

def screenA606900Rows00000_08192 : List CellEndpoint := screenA606900Rows00000_04096++screenA606900Rows04096_08192
theorem screenA606900Block00000_08192 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00000 screenA606900Boundary08192 screenA606900Rows00000_08192 :=
  screenA606900Block00000_04096.append screenA606900Block04096_08192

def screenA606900Rows08192_09216 : List CellEndpoint := screenA606900Rows08192_08704++screenA606900Rows08704_09216
theorem screenA606900Block08192_09216 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08192 screenA606900Boundary09216 screenA606900Rows08192_09216 :=
  screenA606900Block08192_08704.append screenA606900Block08704_09216

def screenA606900Rows09216_10240 : List CellEndpoint := screenA606900Rows09216_09728++screenA606900Rows09728_10240
theorem screenA606900Block09216_10240 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09216 screenA606900Boundary10240 screenA606900Rows09216_10240 :=
  screenA606900Block09216_09728.append screenA606900Block09728_10240

def screenA606900Rows08192_10240 : List CellEndpoint := screenA606900Rows08192_09216++screenA606900Rows09216_10240
theorem screenA606900Block08192_10240 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08192 screenA606900Boundary10240 screenA606900Rows08192_10240 :=
  screenA606900Block08192_09216.append screenA606900Block09216_10240

def screenA606900Rows10240_11264 : List CellEndpoint := screenA606900Rows10240_10752++screenA606900Rows10752_11264
theorem screenA606900Block10240_11264 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10240 screenA606900Boundary11264 screenA606900Rows10240_11264 :=
  screenA606900Block10240_10752.append screenA606900Block10752_11264

def screenA606900Rows11264_12288 : List CellEndpoint := screenA606900Rows11264_11776++screenA606900Rows11776_12288
theorem screenA606900Block11264_12288 : GridCertificateBlock screenA606900Parameters screenA606900Boundary11264 screenA606900Boundary12288 screenA606900Rows11264_12288 :=
  screenA606900Block11264_11776.append screenA606900Block11776_12288

def screenA606900Rows10240_12288 : List CellEndpoint := screenA606900Rows10240_11264++screenA606900Rows11264_12288
theorem screenA606900Block10240_12288 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10240 screenA606900Boundary12288 screenA606900Rows10240_12288 :=
  screenA606900Block10240_11264.append screenA606900Block11264_12288

def screenA606900Rows08192_12288 : List CellEndpoint := screenA606900Rows08192_10240++screenA606900Rows10240_12288
theorem screenA606900Block08192_12288 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08192 screenA606900Boundary12288 screenA606900Rows08192_12288 :=
  screenA606900Block08192_10240.append screenA606900Block10240_12288

def screenA606900Rows12288_13312 : List CellEndpoint := screenA606900Rows12288_12800++screenA606900Rows12800_13312
theorem screenA606900Block12288_13312 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12288 screenA606900Boundary13312 screenA606900Rows12288_13312 :=
  screenA606900Block12288_12800.append screenA606900Block12800_13312

def screenA606900Rows13312_14336 : List CellEndpoint := screenA606900Rows13312_13824++screenA606900Rows13824_14336
theorem screenA606900Block13312_14336 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13312 screenA606900Boundary14336 screenA606900Rows13312_14336 :=
  screenA606900Block13312_13824.append screenA606900Block13824_14336

def screenA606900Rows12288_14336 : List CellEndpoint := screenA606900Rows12288_13312++screenA606900Rows13312_14336
theorem screenA606900Block12288_14336 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12288 screenA606900Boundary14336 screenA606900Rows12288_14336 :=
  screenA606900Block12288_13312.append screenA606900Block13312_14336

def screenA606900Rows14336_15360 : List CellEndpoint := screenA606900Rows14336_14848++screenA606900Rows14848_15360
theorem screenA606900Block14336_15360 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14336 screenA606900Boundary15360 screenA606900Rows14336_15360 :=
  screenA606900Block14336_14848.append screenA606900Block14848_15360

def screenA606900Rows15360_16384 : List CellEndpoint := screenA606900Rows15360_15872++screenA606900Rows15872_16384
theorem screenA606900Block15360_16384 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15360 screenA606900Boundary16384 screenA606900Rows15360_16384 :=
  screenA606900Block15360_15872.append screenA606900Block15872_16384

def screenA606900Rows14336_16384 : List CellEndpoint := screenA606900Rows14336_15360++screenA606900Rows15360_16384
theorem screenA606900Block14336_16384 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14336 screenA606900Boundary16384 screenA606900Rows14336_16384 :=
  screenA606900Block14336_15360.append screenA606900Block15360_16384

def screenA606900Rows12288_16384 : List CellEndpoint := screenA606900Rows12288_14336++screenA606900Rows14336_16384
theorem screenA606900Block12288_16384 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12288 screenA606900Boundary16384 screenA606900Rows12288_16384 :=
  screenA606900Block12288_14336.append screenA606900Block14336_16384

def screenA606900Rows08192_16384 : List CellEndpoint := screenA606900Rows08192_12288++screenA606900Rows12288_16384
theorem screenA606900Block08192_16384 : GridCertificateBlock screenA606900Parameters screenA606900Boundary08192 screenA606900Boundary16384 screenA606900Rows08192_16384 :=
  screenA606900Block08192_12288.append screenA606900Block12288_16384

def screenA606900Rows00000_16384 : List CellEndpoint := screenA606900Rows00000_08192++screenA606900Rows08192_16384
theorem screenA606900Block00000_16384 : GridCertificateBlock screenA606900Parameters screenA606900Boundary00000 screenA606900Boundary16384 screenA606900Rows00000_16384 :=
  screenA606900Block00000_08192.append screenA606900Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenA606900Length : screenA606900Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenA606900Block00000_16384 rfl rfl
theorem screenA606900Cells : checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 0 screenA606900Rows00000_16384 = true :=
  screenA606900Block00000_16384.quantiles
theorem screenA606900Meta : checkEndpointMeta 3124022214288850000 ⟨8000000,8000000⟩ 0 screenA606900Rows00000_16384 = true :=
  screenA606900Block00000_16384.metadata
theorem screenA606900Moments : screenA606900Parameters.cutBounds.Block 497000 28
    (fastRoundedRows 497000 28 0 screenA606900Rows00000_16384) MomentAccumulator.empty
    screenA606900Boundary00000.lowSuffix screenA606900Boundary16384.highPrefix MomentAccumulator.empty :=
  screenA606900Block00000_16384.moments

end V8.RealModel.ScreenGrid
