import V8Math.ScreenA130300Data00000
import V8Math.ScreenA130300Data00512
import V8Math.ScreenA130300Data01024
import V8Math.ScreenA130300Data01536
import V8Math.ScreenA130300Data02048
import V8Math.ScreenA130300Data02560
import V8Math.ScreenA130300Data03072
import V8Math.ScreenA130300Data03584
import V8Math.ScreenA130300Data04096
import V8Math.ScreenA130300Data04608
import V8Math.ScreenA130300Data05120
import V8Math.ScreenA130300Data05632
import V8Math.ScreenA130300Data06144
import V8Math.ScreenA130300Data06656
import V8Math.ScreenA130300Data07168
import V8Math.ScreenA130300Data07680
import V8Math.ScreenA130300Data08192
import V8Math.ScreenA130300Data08704
import V8Math.ScreenA130300Data09216
import V8Math.ScreenA130300Data09728
import V8Math.ScreenA130300Data10240
import V8Math.ScreenA130300Data10752
import V8Math.ScreenA130300Data11264
import V8Math.ScreenA130300Data11776
import V8Math.ScreenA130300Data12288
import V8Math.ScreenA130300Data12800
import V8Math.ScreenA130300Data13312
import V8Math.ScreenA130300Data13824
import V8Math.ScreenA130300Data14336
import V8Math.ScreenA130300Data14848
import V8Math.ScreenA130300Data15360
import V8Math.ScreenA130300Data15872

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA130300Rows00000_01024 : List CellEndpoint := screenA130300Rows00000_00512++screenA130300Rows00512_01024
theorem screenA130300Block00000_01024 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00000 screenA130300Boundary01024 screenA130300Rows00000_01024 :=
  screenA130300Block00000_00512.append screenA130300Block00512_01024

def screenA130300Rows01024_02048 : List CellEndpoint := screenA130300Rows01024_01536++screenA130300Rows01536_02048
theorem screenA130300Block01024_02048 : GridCertificateBlock screenA130300Parameters screenA130300Boundary01024 screenA130300Boundary02048 screenA130300Rows01024_02048 :=
  screenA130300Block01024_01536.append screenA130300Block01536_02048

def screenA130300Rows00000_02048 : List CellEndpoint := screenA130300Rows00000_01024++screenA130300Rows01024_02048
theorem screenA130300Block00000_02048 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00000 screenA130300Boundary02048 screenA130300Rows00000_02048 :=
  screenA130300Block00000_01024.append screenA130300Block01024_02048

def screenA130300Rows02048_03072 : List CellEndpoint := screenA130300Rows02048_02560++screenA130300Rows02560_03072
theorem screenA130300Block02048_03072 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02048 screenA130300Boundary03072 screenA130300Rows02048_03072 :=
  screenA130300Block02048_02560.append screenA130300Block02560_03072

def screenA130300Rows03072_04096 : List CellEndpoint := screenA130300Rows03072_03584++screenA130300Rows03584_04096
theorem screenA130300Block03072_04096 : GridCertificateBlock screenA130300Parameters screenA130300Boundary03072 screenA130300Boundary04096 screenA130300Rows03072_04096 :=
  screenA130300Block03072_03584.append screenA130300Block03584_04096

def screenA130300Rows02048_04096 : List CellEndpoint := screenA130300Rows02048_03072++screenA130300Rows03072_04096
theorem screenA130300Block02048_04096 : GridCertificateBlock screenA130300Parameters screenA130300Boundary02048 screenA130300Boundary04096 screenA130300Rows02048_04096 :=
  screenA130300Block02048_03072.append screenA130300Block03072_04096

def screenA130300Rows00000_04096 : List CellEndpoint := screenA130300Rows00000_02048++screenA130300Rows02048_04096
theorem screenA130300Block00000_04096 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00000 screenA130300Boundary04096 screenA130300Rows00000_04096 :=
  screenA130300Block00000_02048.append screenA130300Block02048_04096

def screenA130300Rows04096_05120 : List CellEndpoint := screenA130300Rows04096_04608++screenA130300Rows04608_05120
theorem screenA130300Block04096_05120 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04096 screenA130300Boundary05120 screenA130300Rows04096_05120 :=
  screenA130300Block04096_04608.append screenA130300Block04608_05120

def screenA130300Rows05120_06144 : List CellEndpoint := screenA130300Rows05120_05632++screenA130300Rows05632_06144
theorem screenA130300Block05120_06144 : GridCertificateBlock screenA130300Parameters screenA130300Boundary05120 screenA130300Boundary06144 screenA130300Rows05120_06144 :=
  screenA130300Block05120_05632.append screenA130300Block05632_06144

def screenA130300Rows04096_06144 : List CellEndpoint := screenA130300Rows04096_05120++screenA130300Rows05120_06144
theorem screenA130300Block04096_06144 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04096 screenA130300Boundary06144 screenA130300Rows04096_06144 :=
  screenA130300Block04096_05120.append screenA130300Block05120_06144

def screenA130300Rows06144_07168 : List CellEndpoint := screenA130300Rows06144_06656++screenA130300Rows06656_07168
theorem screenA130300Block06144_07168 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06144 screenA130300Boundary07168 screenA130300Rows06144_07168 :=
  screenA130300Block06144_06656.append screenA130300Block06656_07168

def screenA130300Rows07168_08192 : List CellEndpoint := screenA130300Rows07168_07680++screenA130300Rows07680_08192
theorem screenA130300Block07168_08192 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07168 screenA130300Boundary08192 screenA130300Rows07168_08192 :=
  screenA130300Block07168_07680.append screenA130300Block07680_08192

def screenA130300Rows06144_08192 : List CellEndpoint := screenA130300Rows06144_07168++screenA130300Rows07168_08192
theorem screenA130300Block06144_08192 : GridCertificateBlock screenA130300Parameters screenA130300Boundary06144 screenA130300Boundary08192 screenA130300Rows06144_08192 :=
  screenA130300Block06144_07168.append screenA130300Block07168_08192

def screenA130300Rows04096_08192 : List CellEndpoint := screenA130300Rows04096_06144++screenA130300Rows06144_08192
theorem screenA130300Block04096_08192 : GridCertificateBlock screenA130300Parameters screenA130300Boundary04096 screenA130300Boundary08192 screenA130300Rows04096_08192 :=
  screenA130300Block04096_06144.append screenA130300Block06144_08192

def screenA130300Rows00000_08192 : List CellEndpoint := screenA130300Rows00000_04096++screenA130300Rows04096_08192
theorem screenA130300Block00000_08192 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00000 screenA130300Boundary08192 screenA130300Rows00000_08192 :=
  screenA130300Block00000_04096.append screenA130300Block04096_08192

def screenA130300Rows08192_09216 : List CellEndpoint := screenA130300Rows08192_08704++screenA130300Rows08704_09216
theorem screenA130300Block08192_09216 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08192 screenA130300Boundary09216 screenA130300Rows08192_09216 :=
  screenA130300Block08192_08704.append screenA130300Block08704_09216

def screenA130300Rows09216_10240 : List CellEndpoint := screenA130300Rows09216_09728++screenA130300Rows09728_10240
theorem screenA130300Block09216_10240 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09216 screenA130300Boundary10240 screenA130300Rows09216_10240 :=
  screenA130300Block09216_09728.append screenA130300Block09728_10240

def screenA130300Rows08192_10240 : List CellEndpoint := screenA130300Rows08192_09216++screenA130300Rows09216_10240
theorem screenA130300Block08192_10240 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08192 screenA130300Boundary10240 screenA130300Rows08192_10240 :=
  screenA130300Block08192_09216.append screenA130300Block09216_10240

def screenA130300Rows10240_11264 : List CellEndpoint := screenA130300Rows10240_10752++screenA130300Rows10752_11264
theorem screenA130300Block10240_11264 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10240 screenA130300Boundary11264 screenA130300Rows10240_11264 :=
  screenA130300Block10240_10752.append screenA130300Block10752_11264

def screenA130300Rows11264_12288 : List CellEndpoint := screenA130300Rows11264_11776++screenA130300Rows11776_12288
theorem screenA130300Block11264_12288 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11264 screenA130300Boundary12288 screenA130300Rows11264_12288 :=
  screenA130300Block11264_11776.append screenA130300Block11776_12288

def screenA130300Rows10240_12288 : List CellEndpoint := screenA130300Rows10240_11264++screenA130300Rows11264_12288
theorem screenA130300Block10240_12288 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10240 screenA130300Boundary12288 screenA130300Rows10240_12288 :=
  screenA130300Block10240_11264.append screenA130300Block11264_12288

def screenA130300Rows08192_12288 : List CellEndpoint := screenA130300Rows08192_10240++screenA130300Rows10240_12288
theorem screenA130300Block08192_12288 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08192 screenA130300Boundary12288 screenA130300Rows08192_12288 :=
  screenA130300Block08192_10240.append screenA130300Block10240_12288

def screenA130300Rows12288_13312 : List CellEndpoint := screenA130300Rows12288_12800++screenA130300Rows12800_13312
theorem screenA130300Block12288_13312 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12288 screenA130300Boundary13312 screenA130300Rows12288_13312 :=
  screenA130300Block12288_12800.append screenA130300Block12800_13312

def screenA130300Rows13312_14336 : List CellEndpoint := screenA130300Rows13312_13824++screenA130300Rows13824_14336
theorem screenA130300Block13312_14336 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13312 screenA130300Boundary14336 screenA130300Rows13312_14336 :=
  screenA130300Block13312_13824.append screenA130300Block13824_14336

def screenA130300Rows12288_14336 : List CellEndpoint := screenA130300Rows12288_13312++screenA130300Rows13312_14336
theorem screenA130300Block12288_14336 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12288 screenA130300Boundary14336 screenA130300Rows12288_14336 :=
  screenA130300Block12288_13312.append screenA130300Block13312_14336

def screenA130300Rows14336_15360 : List CellEndpoint := screenA130300Rows14336_14848++screenA130300Rows14848_15360
theorem screenA130300Block14336_15360 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14336 screenA130300Boundary15360 screenA130300Rows14336_15360 :=
  screenA130300Block14336_14848.append screenA130300Block14848_15360

def screenA130300Rows15360_16384 : List CellEndpoint := screenA130300Rows15360_15872++screenA130300Rows15872_16384
theorem screenA130300Block15360_16384 : GridCertificateBlock screenA130300Parameters screenA130300Boundary15360 screenA130300Boundary16384 screenA130300Rows15360_16384 :=
  screenA130300Block15360_15872.append screenA130300Block15872_16384

def screenA130300Rows14336_16384 : List CellEndpoint := screenA130300Rows14336_15360++screenA130300Rows15360_16384
theorem screenA130300Block14336_16384 : GridCertificateBlock screenA130300Parameters screenA130300Boundary14336 screenA130300Boundary16384 screenA130300Rows14336_16384 :=
  screenA130300Block14336_15360.append screenA130300Block15360_16384

def screenA130300Rows12288_16384 : List CellEndpoint := screenA130300Rows12288_14336++screenA130300Rows14336_16384
theorem screenA130300Block12288_16384 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12288 screenA130300Boundary16384 screenA130300Rows12288_16384 :=
  screenA130300Block12288_14336.append screenA130300Block14336_16384

def screenA130300Rows08192_16384 : List CellEndpoint := screenA130300Rows08192_12288++screenA130300Rows12288_16384
theorem screenA130300Block08192_16384 : GridCertificateBlock screenA130300Parameters screenA130300Boundary08192 screenA130300Boundary16384 screenA130300Rows08192_16384 :=
  screenA130300Block08192_12288.append screenA130300Block12288_16384

def screenA130300Rows00000_16384 : List CellEndpoint := screenA130300Rows00000_08192++screenA130300Rows08192_16384
theorem screenA130300Block00000_16384 : GridCertificateBlock screenA130300Parameters screenA130300Boundary00000 screenA130300Boundary16384 screenA130300Rows00000_16384 :=
  screenA130300Block00000_08192.append screenA130300Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenA130300Length : screenA130300Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenA130300Block00000_16384 rfl rfl
theorem screenA130300Cells : checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 0 screenA130300Rows00000_16384 = true :=
  screenA130300Block00000_16384.quantiles
theorem screenA130300Meta : checkEndpointMeta 3571165441605790000 ⟨8000000,8000000⟩ 0 screenA130300Rows00000_16384 = true :=
  screenA130300Block00000_16384.metadata
theorem screenA130300Moments : screenA130300Parameters.cutBounds.Block 98000 23
    (fastRoundedRows 98000 23 0 screenA130300Rows00000_16384) MomentAccumulator.empty
    screenA130300Boundary00000.lowSuffix screenA130300Boundary16384.highPrefix MomentAccumulator.empty :=
  screenA130300Block00000_16384.moments

end V8.RealModel.ScreenGrid
