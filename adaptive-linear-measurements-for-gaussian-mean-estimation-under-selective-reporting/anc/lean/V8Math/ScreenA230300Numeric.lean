import V8Math.ScreenA230300Data00000
import V8Math.ScreenA230300Data00512
import V8Math.ScreenA230300Data01024
import V8Math.ScreenA230300Data01536
import V8Math.ScreenA230300Data02048
import V8Math.ScreenA230300Data02560
import V8Math.ScreenA230300Data03072
import V8Math.ScreenA230300Data03584
import V8Math.ScreenA230300Data04096
import V8Math.ScreenA230300Data04608
import V8Math.ScreenA230300Data05120
import V8Math.ScreenA230300Data05632
import V8Math.ScreenA230300Data06144
import V8Math.ScreenA230300Data06656
import V8Math.ScreenA230300Data07168
import V8Math.ScreenA230300Data07680
import V8Math.ScreenA230300Data08192
import V8Math.ScreenA230300Data08704
import V8Math.ScreenA230300Data09216
import V8Math.ScreenA230300Data09728
import V8Math.ScreenA230300Data10240
import V8Math.ScreenA230300Data10752
import V8Math.ScreenA230300Data11264
import V8Math.ScreenA230300Data11776
import V8Math.ScreenA230300Data12288
import V8Math.ScreenA230300Data12800
import V8Math.ScreenA230300Data13312
import V8Math.ScreenA230300Data13824
import V8Math.ScreenA230300Data14336
import V8Math.ScreenA230300Data14848
import V8Math.ScreenA230300Data15360
import V8Math.ScreenA230300Data15872

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA230300Rows00000_01024 : List CellEndpoint := screenA230300Rows00000_00512++screenA230300Rows00512_01024
theorem screenA230300Block00000_01024 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00000 screenA230300Boundary01024 screenA230300Rows00000_01024 :=
  screenA230300Block00000_00512.append screenA230300Block00512_01024

def screenA230300Rows01024_02048 : List CellEndpoint := screenA230300Rows01024_01536++screenA230300Rows01536_02048
theorem screenA230300Block01024_02048 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01024 screenA230300Boundary02048 screenA230300Rows01024_02048 :=
  screenA230300Block01024_01536.append screenA230300Block01536_02048

def screenA230300Rows00000_02048 : List CellEndpoint := screenA230300Rows00000_01024++screenA230300Rows01024_02048
theorem screenA230300Block00000_02048 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00000 screenA230300Boundary02048 screenA230300Rows00000_02048 :=
  screenA230300Block00000_01024.append screenA230300Block01024_02048

def screenA230300Rows02048_03072 : List CellEndpoint := screenA230300Rows02048_02560++screenA230300Rows02560_03072
theorem screenA230300Block02048_03072 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02048 screenA230300Boundary03072 screenA230300Rows02048_03072 :=
  screenA230300Block02048_02560.append screenA230300Block02560_03072

def screenA230300Rows03072_04096 : List CellEndpoint := screenA230300Rows03072_03584++screenA230300Rows03584_04096
theorem screenA230300Block03072_04096 : GridCertificateBlock screenA230300Parameters screenA230300Boundary03072 screenA230300Boundary04096 screenA230300Rows03072_04096 :=
  screenA230300Block03072_03584.append screenA230300Block03584_04096

def screenA230300Rows02048_04096 : List CellEndpoint := screenA230300Rows02048_03072++screenA230300Rows03072_04096
theorem screenA230300Block02048_04096 : GridCertificateBlock screenA230300Parameters screenA230300Boundary02048 screenA230300Boundary04096 screenA230300Rows02048_04096 :=
  screenA230300Block02048_03072.append screenA230300Block03072_04096

def screenA230300Rows00000_04096 : List CellEndpoint := screenA230300Rows00000_02048++screenA230300Rows02048_04096
theorem screenA230300Block00000_04096 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00000 screenA230300Boundary04096 screenA230300Rows00000_04096 :=
  screenA230300Block00000_02048.append screenA230300Block02048_04096

def screenA230300Rows04096_05120 : List CellEndpoint := screenA230300Rows04096_04608++screenA230300Rows04608_05120
theorem screenA230300Block04096_05120 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04096 screenA230300Boundary05120 screenA230300Rows04096_05120 :=
  screenA230300Block04096_04608.append screenA230300Block04608_05120

def screenA230300Rows05120_06144 : List CellEndpoint := screenA230300Rows05120_05632++screenA230300Rows05632_06144
theorem screenA230300Block05120_06144 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05120 screenA230300Boundary06144 screenA230300Rows05120_06144 :=
  screenA230300Block05120_05632.append screenA230300Block05632_06144

def screenA230300Rows04096_06144 : List CellEndpoint := screenA230300Rows04096_05120++screenA230300Rows05120_06144
theorem screenA230300Block04096_06144 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04096 screenA230300Boundary06144 screenA230300Rows04096_06144 :=
  screenA230300Block04096_05120.append screenA230300Block05120_06144

def screenA230300Rows06144_07168 : List CellEndpoint := screenA230300Rows06144_06656++screenA230300Rows06656_07168
theorem screenA230300Block06144_07168 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06144 screenA230300Boundary07168 screenA230300Rows06144_07168 :=
  screenA230300Block06144_06656.append screenA230300Block06656_07168

def screenA230300Rows07168_08192 : List CellEndpoint := screenA230300Rows07168_07680++screenA230300Rows07680_08192
theorem screenA230300Block07168_08192 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07168 screenA230300Boundary08192 screenA230300Rows07168_08192 :=
  screenA230300Block07168_07680.append screenA230300Block07680_08192

def screenA230300Rows06144_08192 : List CellEndpoint := screenA230300Rows06144_07168++screenA230300Rows07168_08192
theorem screenA230300Block06144_08192 : GridCertificateBlock screenA230300Parameters screenA230300Boundary06144 screenA230300Boundary08192 screenA230300Rows06144_08192 :=
  screenA230300Block06144_07168.append screenA230300Block07168_08192

def screenA230300Rows04096_08192 : List CellEndpoint := screenA230300Rows04096_06144++screenA230300Rows06144_08192
theorem screenA230300Block04096_08192 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04096 screenA230300Boundary08192 screenA230300Rows04096_08192 :=
  screenA230300Block04096_06144.append screenA230300Block06144_08192

def screenA230300Rows00000_08192 : List CellEndpoint := screenA230300Rows00000_04096++screenA230300Rows04096_08192
theorem screenA230300Block00000_08192 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00000 screenA230300Boundary08192 screenA230300Rows00000_08192 :=
  screenA230300Block00000_04096.append screenA230300Block04096_08192

def screenA230300Rows08192_09216 : List CellEndpoint := screenA230300Rows08192_08704++screenA230300Rows08704_09216
theorem screenA230300Block08192_09216 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08192 screenA230300Boundary09216 screenA230300Rows08192_09216 :=
  screenA230300Block08192_08704.append screenA230300Block08704_09216

def screenA230300Rows09216_10240 : List CellEndpoint := screenA230300Rows09216_09728++screenA230300Rows09728_10240
theorem screenA230300Block09216_10240 : GridCertificateBlock screenA230300Parameters screenA230300Boundary09216 screenA230300Boundary10240 screenA230300Rows09216_10240 :=
  screenA230300Block09216_09728.append screenA230300Block09728_10240

def screenA230300Rows08192_10240 : List CellEndpoint := screenA230300Rows08192_09216++screenA230300Rows09216_10240
theorem screenA230300Block08192_10240 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08192 screenA230300Boundary10240 screenA230300Rows08192_10240 :=
  screenA230300Block08192_09216.append screenA230300Block09216_10240

def screenA230300Rows10240_11264 : List CellEndpoint := screenA230300Rows10240_10752++screenA230300Rows10752_11264
theorem screenA230300Block10240_11264 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10240 screenA230300Boundary11264 screenA230300Rows10240_11264 :=
  screenA230300Block10240_10752.append screenA230300Block10752_11264

def screenA230300Rows11264_12288 : List CellEndpoint := screenA230300Rows11264_11776++screenA230300Rows11776_12288
theorem screenA230300Block11264_12288 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11264 screenA230300Boundary12288 screenA230300Rows11264_12288 :=
  screenA230300Block11264_11776.append screenA230300Block11776_12288

def screenA230300Rows10240_12288 : List CellEndpoint := screenA230300Rows10240_11264++screenA230300Rows11264_12288
theorem screenA230300Block10240_12288 : GridCertificateBlock screenA230300Parameters screenA230300Boundary10240 screenA230300Boundary12288 screenA230300Rows10240_12288 :=
  screenA230300Block10240_11264.append screenA230300Block11264_12288

def screenA230300Rows08192_12288 : List CellEndpoint := screenA230300Rows08192_10240++screenA230300Rows10240_12288
theorem screenA230300Block08192_12288 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08192 screenA230300Boundary12288 screenA230300Rows08192_12288 :=
  screenA230300Block08192_10240.append screenA230300Block10240_12288

def screenA230300Rows12288_13312 : List CellEndpoint := screenA230300Rows12288_12800++screenA230300Rows12800_13312
theorem screenA230300Block12288_13312 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12288 screenA230300Boundary13312 screenA230300Rows12288_13312 :=
  screenA230300Block12288_12800.append screenA230300Block12800_13312

def screenA230300Rows13312_14336 : List CellEndpoint := screenA230300Rows13312_13824++screenA230300Rows13824_14336
theorem screenA230300Block13312_14336 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13312 screenA230300Boundary14336 screenA230300Rows13312_14336 :=
  screenA230300Block13312_13824.append screenA230300Block13824_14336

def screenA230300Rows12288_14336 : List CellEndpoint := screenA230300Rows12288_13312++screenA230300Rows13312_14336
theorem screenA230300Block12288_14336 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12288 screenA230300Boundary14336 screenA230300Rows12288_14336 :=
  screenA230300Block12288_13312.append screenA230300Block13312_14336

def screenA230300Rows14336_15360 : List CellEndpoint := screenA230300Rows14336_14848++screenA230300Rows14848_15360
theorem screenA230300Block14336_15360 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14336 screenA230300Boundary15360 screenA230300Rows14336_15360 :=
  screenA230300Block14336_14848.append screenA230300Block14848_15360

def screenA230300Rows15360_16384 : List CellEndpoint := screenA230300Rows15360_15872++screenA230300Rows15872_16384
theorem screenA230300Block15360_16384 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15360 screenA230300Boundary16384 screenA230300Rows15360_16384 :=
  screenA230300Block15360_15872.append screenA230300Block15872_16384

def screenA230300Rows14336_16384 : List CellEndpoint := screenA230300Rows14336_15360++screenA230300Rows15360_16384
theorem screenA230300Block14336_16384 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14336 screenA230300Boundary16384 screenA230300Rows14336_16384 :=
  screenA230300Block14336_15360.append screenA230300Block15360_16384

def screenA230300Rows12288_16384 : List CellEndpoint := screenA230300Rows12288_14336++screenA230300Rows14336_16384
theorem screenA230300Block12288_16384 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12288 screenA230300Boundary16384 screenA230300Rows12288_16384 :=
  screenA230300Block12288_14336.append screenA230300Block14336_16384

def screenA230300Rows08192_16384 : List CellEndpoint := screenA230300Rows08192_12288++screenA230300Rows12288_16384
theorem screenA230300Block08192_16384 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08192 screenA230300Boundary16384 screenA230300Rows08192_16384 :=
  screenA230300Block08192_12288.append screenA230300Block12288_16384

def screenA230300Rows00000_16384 : List CellEndpoint := screenA230300Rows00000_08192++screenA230300Rows08192_16384
theorem screenA230300Block00000_16384 : GridCertificateBlock screenA230300Parameters screenA230300Boundary00000 screenA230300Boundary16384 screenA230300Rows00000_16384 :=
  screenA230300Block00000_08192.append screenA230300Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenA230300Length : screenA230300Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenA230300Block00000_16384 rfl rfl
theorem screenA230300Cells : checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 0 screenA230300Rows00000_16384 = true :=
  screenA230300Block00000_16384.quantiles
theorem screenA230300Meta : checkEndpointMeta 3364300231004160000 ⟨8000000,8000000⟩ 0 screenA230300Rows00000_16384 = true :=
  screenA230300Block00000_16384.metadata
theorem screenA230300Moments : screenA230300Parameters.cutBounds.Block 178000 25
    (fastRoundedRows 178000 25 0 screenA230300Rows00000_16384) MomentAccumulator.empty
    screenA230300Boundary00000.lowSuffix screenA230300Boundary16384.highPrefix MomentAccumulator.empty :=
  screenA230300Block00000_16384.moments

end V8.RealModel.ScreenGrid
