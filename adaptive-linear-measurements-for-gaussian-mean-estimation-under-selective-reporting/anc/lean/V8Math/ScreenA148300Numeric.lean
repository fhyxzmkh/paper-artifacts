import V8Math.ScreenA148300Data00000
import V8Math.ScreenA148300Data00512
import V8Math.ScreenA148300Data01024
import V8Math.ScreenA148300Data01536
import V8Math.ScreenA148300Data02048
import V8Math.ScreenA148300Data02560
import V8Math.ScreenA148300Data03072
import V8Math.ScreenA148300Data03584
import V8Math.ScreenA148300Data04096
import V8Math.ScreenA148300Data04608
import V8Math.ScreenA148300Data05120
import V8Math.ScreenA148300Data05632
import V8Math.ScreenA148300Data06144
import V8Math.ScreenA148300Data06656
import V8Math.ScreenA148300Data07168
import V8Math.ScreenA148300Data07680
import V8Math.ScreenA148300Data08192
import V8Math.ScreenA148300Data08704
import V8Math.ScreenA148300Data09216
import V8Math.ScreenA148300Data09728
import V8Math.ScreenA148300Data10240
import V8Math.ScreenA148300Data10752
import V8Math.ScreenA148300Data11264
import V8Math.ScreenA148300Data11776
import V8Math.ScreenA148300Data12288
import V8Math.ScreenA148300Data12800
import V8Math.ScreenA148300Data13312
import V8Math.ScreenA148300Data13824
import V8Math.ScreenA148300Data14336
import V8Math.ScreenA148300Data14848
import V8Math.ScreenA148300Data15360
import V8Math.ScreenA148300Data15872

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA148300Rows00000_01024 : List CellEndpoint := screenA148300Rows00000_00512++screenA148300Rows00512_01024
theorem screenA148300Block00000_01024 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00000 screenA148300Boundary01024 screenA148300Rows00000_01024 :=
  screenA148300Block00000_00512.append screenA148300Block00512_01024

def screenA148300Rows01024_02048 : List CellEndpoint := screenA148300Rows01024_01536++screenA148300Rows01536_02048
theorem screenA148300Block01024_02048 : GridCertificateBlock screenA148300Parameters screenA148300Boundary01024 screenA148300Boundary02048 screenA148300Rows01024_02048 :=
  screenA148300Block01024_01536.append screenA148300Block01536_02048

def screenA148300Rows00000_02048 : List CellEndpoint := screenA148300Rows00000_01024++screenA148300Rows01024_02048
theorem screenA148300Block00000_02048 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00000 screenA148300Boundary02048 screenA148300Rows00000_02048 :=
  screenA148300Block00000_01024.append screenA148300Block01024_02048

def screenA148300Rows02048_03072 : List CellEndpoint := screenA148300Rows02048_02560++screenA148300Rows02560_03072
theorem screenA148300Block02048_03072 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02048 screenA148300Boundary03072 screenA148300Rows02048_03072 :=
  screenA148300Block02048_02560.append screenA148300Block02560_03072

def screenA148300Rows03072_04096 : List CellEndpoint := screenA148300Rows03072_03584++screenA148300Rows03584_04096
theorem screenA148300Block03072_04096 : GridCertificateBlock screenA148300Parameters screenA148300Boundary03072 screenA148300Boundary04096 screenA148300Rows03072_04096 :=
  screenA148300Block03072_03584.append screenA148300Block03584_04096

def screenA148300Rows02048_04096 : List CellEndpoint := screenA148300Rows02048_03072++screenA148300Rows03072_04096
theorem screenA148300Block02048_04096 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02048 screenA148300Boundary04096 screenA148300Rows02048_04096 :=
  screenA148300Block02048_03072.append screenA148300Block03072_04096

def screenA148300Rows00000_04096 : List CellEndpoint := screenA148300Rows00000_02048++screenA148300Rows02048_04096
theorem screenA148300Block00000_04096 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00000 screenA148300Boundary04096 screenA148300Rows00000_04096 :=
  screenA148300Block00000_02048.append screenA148300Block02048_04096

def screenA148300Rows04096_05120 : List CellEndpoint := screenA148300Rows04096_04608++screenA148300Rows04608_05120
theorem screenA148300Block04096_05120 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04096 screenA148300Boundary05120 screenA148300Rows04096_05120 :=
  screenA148300Block04096_04608.append screenA148300Block04608_05120

def screenA148300Rows05120_06144 : List CellEndpoint := screenA148300Rows05120_05632++screenA148300Rows05632_06144
theorem screenA148300Block05120_06144 : GridCertificateBlock screenA148300Parameters screenA148300Boundary05120 screenA148300Boundary06144 screenA148300Rows05120_06144 :=
  screenA148300Block05120_05632.append screenA148300Block05632_06144

def screenA148300Rows04096_06144 : List CellEndpoint := screenA148300Rows04096_05120++screenA148300Rows05120_06144
theorem screenA148300Block04096_06144 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04096 screenA148300Boundary06144 screenA148300Rows04096_06144 :=
  screenA148300Block04096_05120.append screenA148300Block05120_06144

def screenA148300Rows06144_07168 : List CellEndpoint := screenA148300Rows06144_06656++screenA148300Rows06656_07168
theorem screenA148300Block06144_07168 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06144 screenA148300Boundary07168 screenA148300Rows06144_07168 :=
  screenA148300Block06144_06656.append screenA148300Block06656_07168

def screenA148300Rows07168_08192 : List CellEndpoint := screenA148300Rows07168_07680++screenA148300Rows07680_08192
theorem screenA148300Block07168_08192 : GridCertificateBlock screenA148300Parameters screenA148300Boundary07168 screenA148300Boundary08192 screenA148300Rows07168_08192 :=
  screenA148300Block07168_07680.append screenA148300Block07680_08192

def screenA148300Rows06144_08192 : List CellEndpoint := screenA148300Rows06144_07168++screenA148300Rows07168_08192
theorem screenA148300Block06144_08192 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06144 screenA148300Boundary08192 screenA148300Rows06144_08192 :=
  screenA148300Block06144_07168.append screenA148300Block07168_08192

def screenA148300Rows04096_08192 : List CellEndpoint := screenA148300Rows04096_06144++screenA148300Rows06144_08192
theorem screenA148300Block04096_08192 : GridCertificateBlock screenA148300Parameters screenA148300Boundary04096 screenA148300Boundary08192 screenA148300Rows04096_08192 :=
  screenA148300Block04096_06144.append screenA148300Block06144_08192

def screenA148300Rows00000_08192 : List CellEndpoint := screenA148300Rows00000_04096++screenA148300Rows04096_08192
theorem screenA148300Block00000_08192 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00000 screenA148300Boundary08192 screenA148300Rows00000_08192 :=
  screenA148300Block00000_04096.append screenA148300Block04096_08192

def screenA148300Rows08192_09216 : List CellEndpoint := screenA148300Rows08192_08704++screenA148300Rows08704_09216
theorem screenA148300Block08192_09216 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08192 screenA148300Boundary09216 screenA148300Rows08192_09216 :=
  screenA148300Block08192_08704.append screenA148300Block08704_09216

def screenA148300Rows09216_10240 : List CellEndpoint := screenA148300Rows09216_09728++screenA148300Rows09728_10240
theorem screenA148300Block09216_10240 : GridCertificateBlock screenA148300Parameters screenA148300Boundary09216 screenA148300Boundary10240 screenA148300Rows09216_10240 :=
  screenA148300Block09216_09728.append screenA148300Block09728_10240

def screenA148300Rows08192_10240 : List CellEndpoint := screenA148300Rows08192_09216++screenA148300Rows09216_10240
theorem screenA148300Block08192_10240 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08192 screenA148300Boundary10240 screenA148300Rows08192_10240 :=
  screenA148300Block08192_09216.append screenA148300Block09216_10240

def screenA148300Rows10240_11264 : List CellEndpoint := screenA148300Rows10240_10752++screenA148300Rows10752_11264
theorem screenA148300Block10240_11264 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10240 screenA148300Boundary11264 screenA148300Rows10240_11264 :=
  screenA148300Block10240_10752.append screenA148300Block10752_11264

def screenA148300Rows11264_12288 : List CellEndpoint := screenA148300Rows11264_11776++screenA148300Rows11776_12288
theorem screenA148300Block11264_12288 : GridCertificateBlock screenA148300Parameters screenA148300Boundary11264 screenA148300Boundary12288 screenA148300Rows11264_12288 :=
  screenA148300Block11264_11776.append screenA148300Block11776_12288

def screenA148300Rows10240_12288 : List CellEndpoint := screenA148300Rows10240_11264++screenA148300Rows11264_12288
theorem screenA148300Block10240_12288 : GridCertificateBlock screenA148300Parameters screenA148300Boundary10240 screenA148300Boundary12288 screenA148300Rows10240_12288 :=
  screenA148300Block10240_11264.append screenA148300Block11264_12288

def screenA148300Rows08192_12288 : List CellEndpoint := screenA148300Rows08192_10240++screenA148300Rows10240_12288
theorem screenA148300Block08192_12288 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08192 screenA148300Boundary12288 screenA148300Rows08192_12288 :=
  screenA148300Block08192_10240.append screenA148300Block10240_12288

def screenA148300Rows12288_13312 : List CellEndpoint := screenA148300Rows12288_12800++screenA148300Rows12800_13312
theorem screenA148300Block12288_13312 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12288 screenA148300Boundary13312 screenA148300Rows12288_13312 :=
  screenA148300Block12288_12800.append screenA148300Block12800_13312

def screenA148300Rows13312_14336 : List CellEndpoint := screenA148300Rows13312_13824++screenA148300Rows13824_14336
theorem screenA148300Block13312_14336 : GridCertificateBlock screenA148300Parameters screenA148300Boundary13312 screenA148300Boundary14336 screenA148300Rows13312_14336 :=
  screenA148300Block13312_13824.append screenA148300Block13824_14336

def screenA148300Rows12288_14336 : List CellEndpoint := screenA148300Rows12288_13312++screenA148300Rows13312_14336
theorem screenA148300Block12288_14336 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12288 screenA148300Boundary14336 screenA148300Rows12288_14336 :=
  screenA148300Block12288_13312.append screenA148300Block13312_14336

def screenA148300Rows14336_15360 : List CellEndpoint := screenA148300Rows14336_14848++screenA148300Rows14848_15360
theorem screenA148300Block14336_15360 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14336 screenA148300Boundary15360 screenA148300Rows14336_15360 :=
  screenA148300Block14336_14848.append screenA148300Block14848_15360

def screenA148300Rows15360_16384 : List CellEndpoint := screenA148300Rows15360_15872++screenA148300Rows15872_16384
theorem screenA148300Block15360_16384 : GridCertificateBlock screenA148300Parameters screenA148300Boundary15360 screenA148300Boundary16384 screenA148300Rows15360_16384 :=
  screenA148300Block15360_15872.append screenA148300Block15872_16384

def screenA148300Rows14336_16384 : List CellEndpoint := screenA148300Rows14336_15360++screenA148300Rows15360_16384
theorem screenA148300Block14336_16384 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14336 screenA148300Boundary16384 screenA148300Rows14336_16384 :=
  screenA148300Block14336_15360.append screenA148300Block15360_16384

def screenA148300Rows12288_16384 : List CellEndpoint := screenA148300Rows12288_14336++screenA148300Rows14336_16384
theorem screenA148300Block12288_16384 : GridCertificateBlock screenA148300Parameters screenA148300Boundary12288 screenA148300Boundary16384 screenA148300Rows12288_16384 :=
  screenA148300Block12288_14336.append screenA148300Block14336_16384

def screenA148300Rows08192_16384 : List CellEndpoint := screenA148300Rows08192_12288++screenA148300Rows12288_16384
theorem screenA148300Block08192_16384 : GridCertificateBlock screenA148300Parameters screenA148300Boundary08192 screenA148300Boundary16384 screenA148300Rows08192_16384 :=
  screenA148300Block08192_12288.append screenA148300Block12288_16384

def screenA148300Rows00000_16384 : List CellEndpoint := screenA148300Rows00000_08192++screenA148300Rows08192_16384
theorem screenA148300Block00000_16384 : GridCertificateBlock screenA148300Parameters screenA148300Boundary00000 screenA148300Boundary16384 screenA148300Rows00000_16384 :=
  screenA148300Block00000_08192.append screenA148300Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenA148300Length : screenA148300Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenA148300Block00000_16384 rfl rfl
theorem screenA148300Cells : checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 0 screenA148300Rows00000_16384 = true :=
  screenA148300Block00000_16384.quantiles
theorem screenA148300Meta : checkEndpointMeta 3539642305760750000 ⟨8000000,8000000⟩ 0 screenA148300Rows00000_16384 = true :=
  screenA148300Block00000_16384.metadata
theorem screenA148300Moments : screenA148300Parameters.cutBounds.Block 113000 24
    (fastRoundedRows 113000 24 0 screenA148300Rows00000_16384) MomentAccumulator.empty
    screenA148300Boundary00000.lowSuffix screenA148300Boundary16384.highPrefix MomentAccumulator.empty :=
  screenA148300Block00000_16384.moments

end V8.RealModel.ScreenGrid
