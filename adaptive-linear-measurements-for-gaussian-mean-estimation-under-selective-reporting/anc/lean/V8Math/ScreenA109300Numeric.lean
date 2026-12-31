import V8Math.ScreenA109300Data00000
import V8Math.ScreenA109300Data00512
import V8Math.ScreenA109300Data01024
import V8Math.ScreenA109300Data01536
import V8Math.ScreenA109300Data02048
import V8Math.ScreenA109300Data02560
import V8Math.ScreenA109300Data03072
import V8Math.ScreenA109300Data03584
import V8Math.ScreenA109300Data04096
import V8Math.ScreenA109300Data04608
import V8Math.ScreenA109300Data05120
import V8Math.ScreenA109300Data05632
import V8Math.ScreenA109300Data06144
import V8Math.ScreenA109300Data06656
import V8Math.ScreenA109300Data07168
import V8Math.ScreenA109300Data07680
import V8Math.ScreenA109300Data08192
import V8Math.ScreenA109300Data08704
import V8Math.ScreenA109300Data09216
import V8Math.ScreenA109300Data09728
import V8Math.ScreenA109300Data10240
import V8Math.ScreenA109300Data10752
import V8Math.ScreenA109300Data11264
import V8Math.ScreenA109300Data11776
import V8Math.ScreenA109300Data12288
import V8Math.ScreenA109300Data12800
import V8Math.ScreenA109300Data13312
import V8Math.ScreenA109300Data13824
import V8Math.ScreenA109300Data14336
import V8Math.ScreenA109300Data14848
import V8Math.ScreenA109300Data15360
import V8Math.ScreenA109300Data15872

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA109300Rows00000_01024 : List CellEndpoint := screenA109300Rows00000_00512++screenA109300Rows00512_01024
theorem screenA109300Block00000_01024 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00000 screenA109300Boundary01024 screenA109300Rows00000_01024 :=
  screenA109300Block00000_00512.append screenA109300Block00512_01024

def screenA109300Rows01024_02048 : List CellEndpoint := screenA109300Rows01024_01536++screenA109300Rows01536_02048
theorem screenA109300Block01024_02048 : GridCertificateBlock screenA109300Parameters screenA109300Boundary01024 screenA109300Boundary02048 screenA109300Rows01024_02048 :=
  screenA109300Block01024_01536.append screenA109300Block01536_02048

def screenA109300Rows00000_02048 : List CellEndpoint := screenA109300Rows00000_01024++screenA109300Rows01024_02048
theorem screenA109300Block00000_02048 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00000 screenA109300Boundary02048 screenA109300Rows00000_02048 :=
  screenA109300Block00000_01024.append screenA109300Block01024_02048

def screenA109300Rows02048_03072 : List CellEndpoint := screenA109300Rows02048_02560++screenA109300Rows02560_03072
theorem screenA109300Block02048_03072 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02048 screenA109300Boundary03072 screenA109300Rows02048_03072 :=
  screenA109300Block02048_02560.append screenA109300Block02560_03072

def screenA109300Rows03072_04096 : List CellEndpoint := screenA109300Rows03072_03584++screenA109300Rows03584_04096
theorem screenA109300Block03072_04096 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03072 screenA109300Boundary04096 screenA109300Rows03072_04096 :=
  screenA109300Block03072_03584.append screenA109300Block03584_04096

def screenA109300Rows02048_04096 : List CellEndpoint := screenA109300Rows02048_03072++screenA109300Rows03072_04096
theorem screenA109300Block02048_04096 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02048 screenA109300Boundary04096 screenA109300Rows02048_04096 :=
  screenA109300Block02048_03072.append screenA109300Block03072_04096

def screenA109300Rows00000_04096 : List CellEndpoint := screenA109300Rows00000_02048++screenA109300Rows02048_04096
theorem screenA109300Block00000_04096 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00000 screenA109300Boundary04096 screenA109300Rows00000_04096 :=
  screenA109300Block00000_02048.append screenA109300Block02048_04096

def screenA109300Rows04096_05120 : List CellEndpoint := screenA109300Rows04096_04608++screenA109300Rows04608_05120
theorem screenA109300Block04096_05120 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04096 screenA109300Boundary05120 screenA109300Rows04096_05120 :=
  screenA109300Block04096_04608.append screenA109300Block04608_05120

def screenA109300Rows05120_06144 : List CellEndpoint := screenA109300Rows05120_05632++screenA109300Rows05632_06144
theorem screenA109300Block05120_06144 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05120 screenA109300Boundary06144 screenA109300Rows05120_06144 :=
  screenA109300Block05120_05632.append screenA109300Block05632_06144

def screenA109300Rows04096_06144 : List CellEndpoint := screenA109300Rows04096_05120++screenA109300Rows05120_06144
theorem screenA109300Block04096_06144 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04096 screenA109300Boundary06144 screenA109300Rows04096_06144 :=
  screenA109300Block04096_05120.append screenA109300Block05120_06144

def screenA109300Rows06144_07168 : List CellEndpoint := screenA109300Rows06144_06656++screenA109300Rows06656_07168
theorem screenA109300Block06144_07168 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06144 screenA109300Boundary07168 screenA109300Rows06144_07168 :=
  screenA109300Block06144_06656.append screenA109300Block06656_07168

def screenA109300Rows07168_08192 : List CellEndpoint := screenA109300Rows07168_07680++screenA109300Rows07680_08192
theorem screenA109300Block07168_08192 : GridCertificateBlock screenA109300Parameters screenA109300Boundary07168 screenA109300Boundary08192 screenA109300Rows07168_08192 :=
  screenA109300Block07168_07680.append screenA109300Block07680_08192

def screenA109300Rows06144_08192 : List CellEndpoint := screenA109300Rows06144_07168++screenA109300Rows07168_08192
theorem screenA109300Block06144_08192 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06144 screenA109300Boundary08192 screenA109300Rows06144_08192 :=
  screenA109300Block06144_07168.append screenA109300Block07168_08192

def screenA109300Rows04096_08192 : List CellEndpoint := screenA109300Rows04096_06144++screenA109300Rows06144_08192
theorem screenA109300Block04096_08192 : GridCertificateBlock screenA109300Parameters screenA109300Boundary04096 screenA109300Boundary08192 screenA109300Rows04096_08192 :=
  screenA109300Block04096_06144.append screenA109300Block06144_08192

def screenA109300Rows00000_08192 : List CellEndpoint := screenA109300Rows00000_04096++screenA109300Rows04096_08192
theorem screenA109300Block00000_08192 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00000 screenA109300Boundary08192 screenA109300Rows00000_08192 :=
  screenA109300Block00000_04096.append screenA109300Block04096_08192

def screenA109300Rows08192_09216 : List CellEndpoint := screenA109300Rows08192_08704++screenA109300Rows08704_09216
theorem screenA109300Block08192_09216 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08192 screenA109300Boundary09216 screenA109300Rows08192_09216 :=
  screenA109300Block08192_08704.append screenA109300Block08704_09216

def screenA109300Rows09216_10240 : List CellEndpoint := screenA109300Rows09216_09728++screenA109300Rows09728_10240
theorem screenA109300Block09216_10240 : GridCertificateBlock screenA109300Parameters screenA109300Boundary09216 screenA109300Boundary10240 screenA109300Rows09216_10240 :=
  screenA109300Block09216_09728.append screenA109300Block09728_10240

def screenA109300Rows08192_10240 : List CellEndpoint := screenA109300Rows08192_09216++screenA109300Rows09216_10240
theorem screenA109300Block08192_10240 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08192 screenA109300Boundary10240 screenA109300Rows08192_10240 :=
  screenA109300Block08192_09216.append screenA109300Block09216_10240

def screenA109300Rows10240_11264 : List CellEndpoint := screenA109300Rows10240_10752++screenA109300Rows10752_11264
theorem screenA109300Block10240_11264 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10240 screenA109300Boundary11264 screenA109300Rows10240_11264 :=
  screenA109300Block10240_10752.append screenA109300Block10752_11264

def screenA109300Rows11264_12288 : List CellEndpoint := screenA109300Rows11264_11776++screenA109300Rows11776_12288
theorem screenA109300Block11264_12288 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11264 screenA109300Boundary12288 screenA109300Rows11264_12288 :=
  screenA109300Block11264_11776.append screenA109300Block11776_12288

def screenA109300Rows10240_12288 : List CellEndpoint := screenA109300Rows10240_11264++screenA109300Rows11264_12288
theorem screenA109300Block10240_12288 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10240 screenA109300Boundary12288 screenA109300Rows10240_12288 :=
  screenA109300Block10240_11264.append screenA109300Block11264_12288

def screenA109300Rows08192_12288 : List CellEndpoint := screenA109300Rows08192_10240++screenA109300Rows10240_12288
theorem screenA109300Block08192_12288 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08192 screenA109300Boundary12288 screenA109300Rows08192_12288 :=
  screenA109300Block08192_10240.append screenA109300Block10240_12288

def screenA109300Rows12288_13312 : List CellEndpoint := screenA109300Rows12288_12800++screenA109300Rows12800_13312
theorem screenA109300Block12288_13312 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12288 screenA109300Boundary13312 screenA109300Rows12288_13312 :=
  screenA109300Block12288_12800.append screenA109300Block12800_13312

def screenA109300Rows13312_14336 : List CellEndpoint := screenA109300Rows13312_13824++screenA109300Rows13824_14336
theorem screenA109300Block13312_14336 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13312 screenA109300Boundary14336 screenA109300Rows13312_14336 :=
  screenA109300Block13312_13824.append screenA109300Block13824_14336

def screenA109300Rows12288_14336 : List CellEndpoint := screenA109300Rows12288_13312++screenA109300Rows13312_14336
theorem screenA109300Block12288_14336 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12288 screenA109300Boundary14336 screenA109300Rows12288_14336 :=
  screenA109300Block12288_13312.append screenA109300Block13312_14336

def screenA109300Rows14336_15360 : List CellEndpoint := screenA109300Rows14336_14848++screenA109300Rows14848_15360
theorem screenA109300Block14336_15360 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14336 screenA109300Boundary15360 screenA109300Rows14336_15360 :=
  screenA109300Block14336_14848.append screenA109300Block14848_15360

def screenA109300Rows15360_16384 : List CellEndpoint := screenA109300Rows15360_15872++screenA109300Rows15872_16384
theorem screenA109300Block15360_16384 : GridCertificateBlock screenA109300Parameters screenA109300Boundary15360 screenA109300Boundary16384 screenA109300Rows15360_16384 :=
  screenA109300Block15360_15872.append screenA109300Block15872_16384

def screenA109300Rows14336_16384 : List CellEndpoint := screenA109300Rows14336_15360++screenA109300Rows15360_16384
theorem screenA109300Block14336_16384 : GridCertificateBlock screenA109300Parameters screenA109300Boundary14336 screenA109300Boundary16384 screenA109300Rows14336_16384 :=
  screenA109300Block14336_15360.append screenA109300Block15360_16384

def screenA109300Rows12288_16384 : List CellEndpoint := screenA109300Rows12288_14336++screenA109300Rows14336_16384
theorem screenA109300Block12288_16384 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12288 screenA109300Boundary16384 screenA109300Rows12288_16384 :=
  screenA109300Block12288_14336.append screenA109300Block14336_16384

def screenA109300Rows08192_16384 : List CellEndpoint := screenA109300Rows08192_12288++screenA109300Rows12288_16384
theorem screenA109300Block08192_16384 : GridCertificateBlock screenA109300Parameters screenA109300Boundary08192 screenA109300Boundary16384 screenA109300Rows08192_16384 :=
  screenA109300Block08192_12288.append screenA109300Block12288_16384

def screenA109300Rows00000_16384 : List CellEndpoint := screenA109300Rows00000_08192++screenA109300Rows08192_16384
theorem screenA109300Block00000_16384 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00000 screenA109300Boundary16384 screenA109300Rows00000_16384 :=
  screenA109300Block00000_08192.append screenA109300Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenA109300Length : screenA109300Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenA109300Block00000_16384 rfl rfl
theorem screenA109300Cells : checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 0 screenA109300Rows00000_16384 = true :=
  screenA109300Block00000_16384.quantiles
theorem screenA109300Meta : checkEndpointMeta 3630088796346110000 ⟨8000000,8000000⟩ 0 screenA109300Rows00000_16384 = true :=
  screenA109300Block00000_16384.metadata
theorem screenA109300Moments : screenA109300Parameters.cutBounds.Block 81000 23
    (fastRoundedRows 81000 23 0 screenA109300Rows00000_16384) MomentAccumulator.empty
    screenA109300Boundary00000.lowSuffix screenA109300Boundary16384.highPrefix MomentAccumulator.empty :=
  screenA109300Block00000_16384.moments

end V8.RealModel.ScreenGrid
