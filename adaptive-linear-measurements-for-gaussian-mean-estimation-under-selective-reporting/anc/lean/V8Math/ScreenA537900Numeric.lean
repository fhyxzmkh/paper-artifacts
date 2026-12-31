import V8Math.ScreenA537900Data00000
import V8Math.ScreenA537900Data00512
import V8Math.ScreenA537900Data01024
import V8Math.ScreenA537900Data01536
import V8Math.ScreenA537900Data02048
import V8Math.ScreenA537900Data02560
import V8Math.ScreenA537900Data03072
import V8Math.ScreenA537900Data03584
import V8Math.ScreenA537900Data04096
import V8Math.ScreenA537900Data04608
import V8Math.ScreenA537900Data05120
import V8Math.ScreenA537900Data05632
import V8Math.ScreenA537900Data06144
import V8Math.ScreenA537900Data06656
import V8Math.ScreenA537900Data07168
import V8Math.ScreenA537900Data07680
import V8Math.ScreenA537900Data08192
import V8Math.ScreenA537900Data08704
import V8Math.ScreenA537900Data09216
import V8Math.ScreenA537900Data09728
import V8Math.ScreenA537900Data10240
import V8Math.ScreenA537900Data10752
import V8Math.ScreenA537900Data11264
import V8Math.ScreenA537900Data11776
import V8Math.ScreenA537900Data12288
import V8Math.ScreenA537900Data12800
import V8Math.ScreenA537900Data13312
import V8Math.ScreenA537900Data13824
import V8Math.ScreenA537900Data14336
import V8Math.ScreenA537900Data14848
import V8Math.ScreenA537900Data15360
import V8Math.ScreenA537900Data15872

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA537900Rows00000_01024 : List CellEndpoint := screenA537900Rows00000_00512++screenA537900Rows00512_01024
theorem screenA537900Block00000_01024 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00000 screenA537900Boundary01024 screenA537900Rows00000_01024 :=
  screenA537900Block00000_00512.append screenA537900Block00512_01024

def screenA537900Rows01024_02048 : List CellEndpoint := screenA537900Rows01024_01536++screenA537900Rows01536_02048
theorem screenA537900Block01024_02048 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01024 screenA537900Boundary02048 screenA537900Rows01024_02048 :=
  screenA537900Block01024_01536.append screenA537900Block01536_02048

def screenA537900Rows00000_02048 : List CellEndpoint := screenA537900Rows00000_01024++screenA537900Rows01024_02048
theorem screenA537900Block00000_02048 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00000 screenA537900Boundary02048 screenA537900Rows00000_02048 :=
  screenA537900Block00000_01024.append screenA537900Block01024_02048

def screenA537900Rows02048_03072 : List CellEndpoint := screenA537900Rows02048_02560++screenA537900Rows02560_03072
theorem screenA537900Block02048_03072 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02048 screenA537900Boundary03072 screenA537900Rows02048_03072 :=
  screenA537900Block02048_02560.append screenA537900Block02560_03072

def screenA537900Rows03072_04096 : List CellEndpoint := screenA537900Rows03072_03584++screenA537900Rows03584_04096
theorem screenA537900Block03072_04096 : GridCertificateBlock screenA537900Parameters screenA537900Boundary03072 screenA537900Boundary04096 screenA537900Rows03072_04096 :=
  screenA537900Block03072_03584.append screenA537900Block03584_04096

def screenA537900Rows02048_04096 : List CellEndpoint := screenA537900Rows02048_03072++screenA537900Rows03072_04096
theorem screenA537900Block02048_04096 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02048 screenA537900Boundary04096 screenA537900Rows02048_04096 :=
  screenA537900Block02048_03072.append screenA537900Block03072_04096

def screenA537900Rows00000_04096 : List CellEndpoint := screenA537900Rows00000_02048++screenA537900Rows02048_04096
theorem screenA537900Block00000_04096 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00000 screenA537900Boundary04096 screenA537900Rows00000_04096 :=
  screenA537900Block00000_02048.append screenA537900Block02048_04096

def screenA537900Rows04096_05120 : List CellEndpoint := screenA537900Rows04096_04608++screenA537900Rows04608_05120
theorem screenA537900Block04096_05120 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04096 screenA537900Boundary05120 screenA537900Rows04096_05120 :=
  screenA537900Block04096_04608.append screenA537900Block04608_05120

def screenA537900Rows05120_06144 : List CellEndpoint := screenA537900Rows05120_05632++screenA537900Rows05632_06144
theorem screenA537900Block05120_06144 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05120 screenA537900Boundary06144 screenA537900Rows05120_06144 :=
  screenA537900Block05120_05632.append screenA537900Block05632_06144

def screenA537900Rows04096_06144 : List CellEndpoint := screenA537900Rows04096_05120++screenA537900Rows05120_06144
theorem screenA537900Block04096_06144 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04096 screenA537900Boundary06144 screenA537900Rows04096_06144 :=
  screenA537900Block04096_05120.append screenA537900Block05120_06144

def screenA537900Rows06144_07168 : List CellEndpoint := screenA537900Rows06144_06656++screenA537900Rows06656_07168
theorem screenA537900Block06144_07168 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06144 screenA537900Boundary07168 screenA537900Rows06144_07168 :=
  screenA537900Block06144_06656.append screenA537900Block06656_07168

def screenA537900Rows07168_08192 : List CellEndpoint := screenA537900Rows07168_07680++screenA537900Rows07680_08192
theorem screenA537900Block07168_08192 : GridCertificateBlock screenA537900Parameters screenA537900Boundary07168 screenA537900Boundary08192 screenA537900Rows07168_08192 :=
  screenA537900Block07168_07680.append screenA537900Block07680_08192

def screenA537900Rows06144_08192 : List CellEndpoint := screenA537900Rows06144_07168++screenA537900Rows07168_08192
theorem screenA537900Block06144_08192 : GridCertificateBlock screenA537900Parameters screenA537900Boundary06144 screenA537900Boundary08192 screenA537900Rows06144_08192 :=
  screenA537900Block06144_07168.append screenA537900Block07168_08192

def screenA537900Rows04096_08192 : List CellEndpoint := screenA537900Rows04096_06144++screenA537900Rows06144_08192
theorem screenA537900Block04096_08192 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04096 screenA537900Boundary08192 screenA537900Rows04096_08192 :=
  screenA537900Block04096_06144.append screenA537900Block06144_08192

def screenA537900Rows00000_08192 : List CellEndpoint := screenA537900Rows00000_04096++screenA537900Rows04096_08192
theorem screenA537900Block00000_08192 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00000 screenA537900Boundary08192 screenA537900Rows00000_08192 :=
  screenA537900Block00000_04096.append screenA537900Block04096_08192

def screenA537900Rows08192_09216 : List CellEndpoint := screenA537900Rows08192_08704++screenA537900Rows08704_09216
theorem screenA537900Block08192_09216 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08192 screenA537900Boundary09216 screenA537900Rows08192_09216 :=
  screenA537900Block08192_08704.append screenA537900Block08704_09216

def screenA537900Rows09216_10240 : List CellEndpoint := screenA537900Rows09216_09728++screenA537900Rows09728_10240
theorem screenA537900Block09216_10240 : GridCertificateBlock screenA537900Parameters screenA537900Boundary09216 screenA537900Boundary10240 screenA537900Rows09216_10240 :=
  screenA537900Block09216_09728.append screenA537900Block09728_10240

def screenA537900Rows08192_10240 : List CellEndpoint := screenA537900Rows08192_09216++screenA537900Rows09216_10240
theorem screenA537900Block08192_10240 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08192 screenA537900Boundary10240 screenA537900Rows08192_10240 :=
  screenA537900Block08192_09216.append screenA537900Block09216_10240

def screenA537900Rows10240_11264 : List CellEndpoint := screenA537900Rows10240_10752++screenA537900Rows10752_11264
theorem screenA537900Block10240_11264 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10240 screenA537900Boundary11264 screenA537900Rows10240_11264 :=
  screenA537900Block10240_10752.append screenA537900Block10752_11264

def screenA537900Rows11264_12288 : List CellEndpoint := screenA537900Rows11264_11776++screenA537900Rows11776_12288
theorem screenA537900Block11264_12288 : GridCertificateBlock screenA537900Parameters screenA537900Boundary11264 screenA537900Boundary12288 screenA537900Rows11264_12288 :=
  screenA537900Block11264_11776.append screenA537900Block11776_12288

def screenA537900Rows10240_12288 : List CellEndpoint := screenA537900Rows10240_11264++screenA537900Rows11264_12288
theorem screenA537900Block10240_12288 : GridCertificateBlock screenA537900Parameters screenA537900Boundary10240 screenA537900Boundary12288 screenA537900Rows10240_12288 :=
  screenA537900Block10240_11264.append screenA537900Block11264_12288

def screenA537900Rows08192_12288 : List CellEndpoint := screenA537900Rows08192_10240++screenA537900Rows10240_12288
theorem screenA537900Block08192_12288 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08192 screenA537900Boundary12288 screenA537900Rows08192_12288 :=
  screenA537900Block08192_10240.append screenA537900Block10240_12288

def screenA537900Rows12288_13312 : List CellEndpoint := screenA537900Rows12288_12800++screenA537900Rows12800_13312
theorem screenA537900Block12288_13312 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12288 screenA537900Boundary13312 screenA537900Rows12288_13312 :=
  screenA537900Block12288_12800.append screenA537900Block12800_13312

def screenA537900Rows13312_14336 : List CellEndpoint := screenA537900Rows13312_13824++screenA537900Rows13824_14336
theorem screenA537900Block13312_14336 : GridCertificateBlock screenA537900Parameters screenA537900Boundary13312 screenA537900Boundary14336 screenA537900Rows13312_14336 :=
  screenA537900Block13312_13824.append screenA537900Block13824_14336

def screenA537900Rows12288_14336 : List CellEndpoint := screenA537900Rows12288_13312++screenA537900Rows13312_14336
theorem screenA537900Block12288_14336 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12288 screenA537900Boundary14336 screenA537900Rows12288_14336 :=
  screenA537900Block12288_13312.append screenA537900Block13312_14336

def screenA537900Rows14336_15360 : List CellEndpoint := screenA537900Rows14336_14848++screenA537900Rows14848_15360
theorem screenA537900Block14336_15360 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14336 screenA537900Boundary15360 screenA537900Rows14336_15360 :=
  screenA537900Block14336_14848.append screenA537900Block14848_15360

def screenA537900Rows15360_16384 : List CellEndpoint := screenA537900Rows15360_15872++screenA537900Rows15872_16384
theorem screenA537900Block15360_16384 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15360 screenA537900Boundary16384 screenA537900Rows15360_16384 :=
  screenA537900Block15360_15872.append screenA537900Block15872_16384

def screenA537900Rows14336_16384 : List CellEndpoint := screenA537900Rows14336_15360++screenA537900Rows15360_16384
theorem screenA537900Block14336_16384 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14336 screenA537900Boundary16384 screenA537900Rows14336_16384 :=
  screenA537900Block14336_15360.append screenA537900Block15360_16384

def screenA537900Rows12288_16384 : List CellEndpoint := screenA537900Rows12288_14336++screenA537900Rows14336_16384
theorem screenA537900Block12288_16384 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12288 screenA537900Boundary16384 screenA537900Rows12288_16384 :=
  screenA537900Block12288_14336.append screenA537900Block14336_16384

def screenA537900Rows08192_16384 : List CellEndpoint := screenA537900Rows08192_12288++screenA537900Rows12288_16384
theorem screenA537900Block08192_16384 : GridCertificateBlock screenA537900Parameters screenA537900Boundary08192 screenA537900Boundary16384 screenA537900Rows08192_16384 :=
  screenA537900Block08192_12288.append screenA537900Block12288_16384

def screenA537900Rows00000_16384 : List CellEndpoint := screenA537900Rows00000_08192++screenA537900Rows08192_16384
theorem screenA537900Block00000_16384 : GridCertificateBlock screenA537900Parameters screenA537900Boundary00000 screenA537900Boundary16384 screenA537900Rows00000_16384 :=
  screenA537900Block00000_08192.append screenA537900Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenA537900Length : screenA537900Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenA537900Block00000_16384 rfl rfl
theorem screenA537900Cells : checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 0 screenA537900Rows00000_16384 = true :=
  screenA537900Block00000_16384.quantiles
theorem screenA537900Meta : checkEndpointMeta 3167065896714860000 ⟨8000000,8000000⟩ 0 screenA537900Rows00000_16384 = true :=
  screenA537900Block00000_16384.metadata
theorem screenA537900Moments : screenA537900Parameters.cutBounds.Block 440000 28
    (fastRoundedRows 440000 28 0 screenA537900Rows00000_16384) MomentAccumulator.empty
    screenA537900Boundary00000.lowSuffix screenA537900Boundary16384.highPrefix MomentAccumulator.empty :=
  screenA537900Block00000_16384.moments

end V8.RealModel.ScreenGrid
