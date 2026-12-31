import V8Math.ScreenA322300Data00000
import V8Math.ScreenA322300Data00512
import V8Math.ScreenA322300Data01024
import V8Math.ScreenA322300Data01536
import V8Math.ScreenA322300Data02048
import V8Math.ScreenA322300Data02560
import V8Math.ScreenA322300Data03072
import V8Math.ScreenA322300Data03584
import V8Math.ScreenA322300Data04096
import V8Math.ScreenA322300Data04608
import V8Math.ScreenA322300Data05120
import V8Math.ScreenA322300Data05632
import V8Math.ScreenA322300Data06144
import V8Math.ScreenA322300Data06656
import V8Math.ScreenA322300Data07168
import V8Math.ScreenA322300Data07680
import V8Math.ScreenA322300Data08192
import V8Math.ScreenA322300Data08704
import V8Math.ScreenA322300Data09216
import V8Math.ScreenA322300Data09728
import V8Math.ScreenA322300Data10240
import V8Math.ScreenA322300Data10752
import V8Math.ScreenA322300Data11264
import V8Math.ScreenA322300Data11776
import V8Math.ScreenA322300Data12288
import V8Math.ScreenA322300Data12800
import V8Math.ScreenA322300Data13312
import V8Math.ScreenA322300Data13824
import V8Math.ScreenA322300Data14336
import V8Math.ScreenA322300Data14848
import V8Math.ScreenA322300Data15360
import V8Math.ScreenA322300Data15872

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA322300Rows00000_01024 : List CellEndpoint := screenA322300Rows00000_00512++screenA322300Rows00512_01024
theorem screenA322300Block00000_01024 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00000 screenA322300Boundary01024 screenA322300Rows00000_01024 :=
  screenA322300Block00000_00512.append screenA322300Block00512_01024

def screenA322300Rows01024_02048 : List CellEndpoint := screenA322300Rows01024_01536++screenA322300Rows01536_02048
theorem screenA322300Block01024_02048 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01024 screenA322300Boundary02048 screenA322300Rows01024_02048 :=
  screenA322300Block01024_01536.append screenA322300Block01536_02048

def screenA322300Rows00000_02048 : List CellEndpoint := screenA322300Rows00000_01024++screenA322300Rows01024_02048
theorem screenA322300Block00000_02048 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00000 screenA322300Boundary02048 screenA322300Rows00000_02048 :=
  screenA322300Block00000_01024.append screenA322300Block01024_02048

def screenA322300Rows02048_03072 : List CellEndpoint := screenA322300Rows02048_02560++screenA322300Rows02560_03072
theorem screenA322300Block02048_03072 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02048 screenA322300Boundary03072 screenA322300Rows02048_03072 :=
  screenA322300Block02048_02560.append screenA322300Block02560_03072

def screenA322300Rows03072_04096 : List CellEndpoint := screenA322300Rows03072_03584++screenA322300Rows03584_04096
theorem screenA322300Block03072_04096 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03072 screenA322300Boundary04096 screenA322300Rows03072_04096 :=
  screenA322300Block03072_03584.append screenA322300Block03584_04096

def screenA322300Rows02048_04096 : List CellEndpoint := screenA322300Rows02048_03072++screenA322300Rows03072_04096
theorem screenA322300Block02048_04096 : GridCertificateBlock screenA322300Parameters screenA322300Boundary02048 screenA322300Boundary04096 screenA322300Rows02048_04096 :=
  screenA322300Block02048_03072.append screenA322300Block03072_04096

def screenA322300Rows00000_04096 : List CellEndpoint := screenA322300Rows00000_02048++screenA322300Rows02048_04096
theorem screenA322300Block00000_04096 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00000 screenA322300Boundary04096 screenA322300Rows00000_04096 :=
  screenA322300Block00000_02048.append screenA322300Block02048_04096

def screenA322300Rows04096_05120 : List CellEndpoint := screenA322300Rows04096_04608++screenA322300Rows04608_05120
theorem screenA322300Block04096_05120 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04096 screenA322300Boundary05120 screenA322300Rows04096_05120 :=
  screenA322300Block04096_04608.append screenA322300Block04608_05120

def screenA322300Rows05120_06144 : List CellEndpoint := screenA322300Rows05120_05632++screenA322300Rows05632_06144
theorem screenA322300Block05120_06144 : GridCertificateBlock screenA322300Parameters screenA322300Boundary05120 screenA322300Boundary06144 screenA322300Rows05120_06144 :=
  screenA322300Block05120_05632.append screenA322300Block05632_06144

def screenA322300Rows04096_06144 : List CellEndpoint := screenA322300Rows04096_05120++screenA322300Rows05120_06144
theorem screenA322300Block04096_06144 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04096 screenA322300Boundary06144 screenA322300Rows04096_06144 :=
  screenA322300Block04096_05120.append screenA322300Block05120_06144

def screenA322300Rows06144_07168 : List CellEndpoint := screenA322300Rows06144_06656++screenA322300Rows06656_07168
theorem screenA322300Block06144_07168 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06144 screenA322300Boundary07168 screenA322300Rows06144_07168 :=
  screenA322300Block06144_06656.append screenA322300Block06656_07168

def screenA322300Rows07168_08192 : List CellEndpoint := screenA322300Rows07168_07680++screenA322300Rows07680_08192
theorem screenA322300Block07168_08192 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07168 screenA322300Boundary08192 screenA322300Rows07168_08192 :=
  screenA322300Block07168_07680.append screenA322300Block07680_08192

def screenA322300Rows06144_08192 : List CellEndpoint := screenA322300Rows06144_07168++screenA322300Rows07168_08192
theorem screenA322300Block06144_08192 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06144 screenA322300Boundary08192 screenA322300Rows06144_08192 :=
  screenA322300Block06144_07168.append screenA322300Block07168_08192

def screenA322300Rows04096_08192 : List CellEndpoint := screenA322300Rows04096_06144++screenA322300Rows06144_08192
theorem screenA322300Block04096_08192 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04096 screenA322300Boundary08192 screenA322300Rows04096_08192 :=
  screenA322300Block04096_06144.append screenA322300Block06144_08192

def screenA322300Rows00000_08192 : List CellEndpoint := screenA322300Rows00000_04096++screenA322300Rows04096_08192
theorem screenA322300Block00000_08192 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00000 screenA322300Boundary08192 screenA322300Rows00000_08192 :=
  screenA322300Block00000_04096.append screenA322300Block04096_08192

def screenA322300Rows08192_09216 : List CellEndpoint := screenA322300Rows08192_08704++screenA322300Rows08704_09216
theorem screenA322300Block08192_09216 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08192 screenA322300Boundary09216 screenA322300Rows08192_09216 :=
  screenA322300Block08192_08704.append screenA322300Block08704_09216

def screenA322300Rows09216_10240 : List CellEndpoint := screenA322300Rows09216_09728++screenA322300Rows09728_10240
theorem screenA322300Block09216_10240 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09216 screenA322300Boundary10240 screenA322300Rows09216_10240 :=
  screenA322300Block09216_09728.append screenA322300Block09728_10240

def screenA322300Rows08192_10240 : List CellEndpoint := screenA322300Rows08192_09216++screenA322300Rows09216_10240
theorem screenA322300Block08192_10240 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08192 screenA322300Boundary10240 screenA322300Rows08192_10240 :=
  screenA322300Block08192_09216.append screenA322300Block09216_10240

def screenA322300Rows10240_11264 : List CellEndpoint := screenA322300Rows10240_10752++screenA322300Rows10752_11264
theorem screenA322300Block10240_11264 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10240 screenA322300Boundary11264 screenA322300Rows10240_11264 :=
  screenA322300Block10240_10752.append screenA322300Block10752_11264

def screenA322300Rows11264_12288 : List CellEndpoint := screenA322300Rows11264_11776++screenA322300Rows11776_12288
theorem screenA322300Block11264_12288 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11264 screenA322300Boundary12288 screenA322300Rows11264_12288 :=
  screenA322300Block11264_11776.append screenA322300Block11776_12288

def screenA322300Rows10240_12288 : List CellEndpoint := screenA322300Rows10240_11264++screenA322300Rows11264_12288
theorem screenA322300Block10240_12288 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10240 screenA322300Boundary12288 screenA322300Rows10240_12288 :=
  screenA322300Block10240_11264.append screenA322300Block11264_12288

def screenA322300Rows08192_12288 : List CellEndpoint := screenA322300Rows08192_10240++screenA322300Rows10240_12288
theorem screenA322300Block08192_12288 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08192 screenA322300Boundary12288 screenA322300Rows08192_12288 :=
  screenA322300Block08192_10240.append screenA322300Block10240_12288

def screenA322300Rows12288_13312 : List CellEndpoint := screenA322300Rows12288_12800++screenA322300Rows12800_13312
theorem screenA322300Block12288_13312 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12288 screenA322300Boundary13312 screenA322300Rows12288_13312 :=
  screenA322300Block12288_12800.append screenA322300Block12800_13312

def screenA322300Rows13312_14336 : List CellEndpoint := screenA322300Rows13312_13824++screenA322300Rows13824_14336
theorem screenA322300Block13312_14336 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13312 screenA322300Boundary14336 screenA322300Rows13312_14336 :=
  screenA322300Block13312_13824.append screenA322300Block13824_14336

def screenA322300Rows12288_14336 : List CellEndpoint := screenA322300Rows12288_13312++screenA322300Rows13312_14336
theorem screenA322300Block12288_14336 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12288 screenA322300Boundary14336 screenA322300Rows12288_14336 :=
  screenA322300Block12288_13312.append screenA322300Block13312_14336

def screenA322300Rows14336_15360 : List CellEndpoint := screenA322300Rows14336_14848++screenA322300Rows14848_15360
theorem screenA322300Block14336_15360 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14336 screenA322300Boundary15360 screenA322300Rows14336_15360 :=
  screenA322300Block14336_14848.append screenA322300Block14848_15360

def screenA322300Rows15360_16384 : List CellEndpoint := screenA322300Rows15360_15872++screenA322300Rows15872_16384
theorem screenA322300Block15360_16384 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15360 screenA322300Boundary16384 screenA322300Rows15360_16384 :=
  screenA322300Block15360_15872.append screenA322300Block15872_16384

def screenA322300Rows14336_16384 : List CellEndpoint := screenA322300Rows14336_15360++screenA322300Rows15360_16384
theorem screenA322300Block14336_16384 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14336 screenA322300Boundary16384 screenA322300Rows14336_16384 :=
  screenA322300Block14336_15360.append screenA322300Block15360_16384

def screenA322300Rows12288_16384 : List CellEndpoint := screenA322300Rows12288_14336++screenA322300Rows14336_16384
theorem screenA322300Block12288_16384 : GridCertificateBlock screenA322300Parameters screenA322300Boundary12288 screenA322300Boundary16384 screenA322300Rows12288_16384 :=
  screenA322300Block12288_14336.append screenA322300Block14336_16384

def screenA322300Rows08192_16384 : List CellEndpoint := screenA322300Rows08192_12288++screenA322300Rows12288_16384
theorem screenA322300Block08192_16384 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08192 screenA322300Boundary16384 screenA322300Rows08192_16384 :=
  screenA322300Block08192_12288.append screenA322300Block12288_16384

def screenA322300Rows00000_16384 : List CellEndpoint := screenA322300Rows00000_08192++screenA322300Rows08192_16384
theorem screenA322300Block00000_16384 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00000 screenA322300Boundary16384 screenA322300Rows00000_16384 :=
  screenA322300Block00000_08192.append screenA322300Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenA322300Length : screenA322300Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenA322300Block00000_16384 rfl rfl
theorem screenA322300Cells : checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 0 screenA322300Rows00000_16384 = true :=
  screenA322300Block00000_16384.quantiles
theorem screenA322300Meta : checkEndpointMeta 3280821899534410000 ⟨8000000,8000000⟩ 0 screenA322300Rows00000_16384 = true :=
  screenA322300Block00000_16384.metadata
theorem screenA322300Moments : screenA322300Parameters.cutBounds.Block 255000 26
    (fastRoundedRows 255000 26 0 screenA322300Rows00000_16384) MomentAccumulator.empty
    screenA322300Boundary00000.lowSuffix screenA322300Boundary16384.highPrefix MomentAccumulator.empty :=
  screenA322300Block00000_16384.moments

end V8.RealModel.ScreenGrid
