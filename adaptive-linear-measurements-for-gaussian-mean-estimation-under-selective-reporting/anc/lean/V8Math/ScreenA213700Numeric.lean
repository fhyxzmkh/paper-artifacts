import V8Math.ScreenA213700Data00000
import V8Math.ScreenA213700Data00512
import V8Math.ScreenA213700Data01024
import V8Math.ScreenA213700Data01536
import V8Math.ScreenA213700Data02048
import V8Math.ScreenA213700Data02560
import V8Math.ScreenA213700Data03072
import V8Math.ScreenA213700Data03584
import V8Math.ScreenA213700Data04096
import V8Math.ScreenA213700Data04608
import V8Math.ScreenA213700Data05120
import V8Math.ScreenA213700Data05632
import V8Math.ScreenA213700Data06144
import V8Math.ScreenA213700Data06656
import V8Math.ScreenA213700Data07168
import V8Math.ScreenA213700Data07680
import V8Math.ScreenA213700Data08192
import V8Math.ScreenA213700Data08704
import V8Math.ScreenA213700Data09216
import V8Math.ScreenA213700Data09728
import V8Math.ScreenA213700Data10240
import V8Math.ScreenA213700Data10752
import V8Math.ScreenA213700Data11264
import V8Math.ScreenA213700Data11776
import V8Math.ScreenA213700Data12288
import V8Math.ScreenA213700Data12800
import V8Math.ScreenA213700Data13312
import V8Math.ScreenA213700Data13824
import V8Math.ScreenA213700Data14336
import V8Math.ScreenA213700Data14848
import V8Math.ScreenA213700Data15360
import V8Math.ScreenA213700Data15872

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA213700Rows00000_01024 : List CellEndpoint := screenA213700Rows00000_00512++screenA213700Rows00512_01024
theorem screenA213700Block00000_01024 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00000 screenA213700Boundary01024 screenA213700Rows00000_01024 :=
  screenA213700Block00000_00512.append screenA213700Block00512_01024

def screenA213700Rows01024_02048 : List CellEndpoint := screenA213700Rows01024_01536++screenA213700Rows01536_02048
theorem screenA213700Block01024_02048 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01024 screenA213700Boundary02048 screenA213700Rows01024_02048 :=
  screenA213700Block01024_01536.append screenA213700Block01536_02048

def screenA213700Rows00000_02048 : List CellEndpoint := screenA213700Rows00000_01024++screenA213700Rows01024_02048
theorem screenA213700Block00000_02048 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00000 screenA213700Boundary02048 screenA213700Rows00000_02048 :=
  screenA213700Block00000_01024.append screenA213700Block01024_02048

def screenA213700Rows02048_03072 : List CellEndpoint := screenA213700Rows02048_02560++screenA213700Rows02560_03072
theorem screenA213700Block02048_03072 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02048 screenA213700Boundary03072 screenA213700Rows02048_03072 :=
  screenA213700Block02048_02560.append screenA213700Block02560_03072

def screenA213700Rows03072_04096 : List CellEndpoint := screenA213700Rows03072_03584++screenA213700Rows03584_04096
theorem screenA213700Block03072_04096 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03072 screenA213700Boundary04096 screenA213700Rows03072_04096 :=
  screenA213700Block03072_03584.append screenA213700Block03584_04096

def screenA213700Rows02048_04096 : List CellEndpoint := screenA213700Rows02048_03072++screenA213700Rows03072_04096
theorem screenA213700Block02048_04096 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02048 screenA213700Boundary04096 screenA213700Rows02048_04096 :=
  screenA213700Block02048_03072.append screenA213700Block03072_04096

def screenA213700Rows00000_04096 : List CellEndpoint := screenA213700Rows00000_02048++screenA213700Rows02048_04096
theorem screenA213700Block00000_04096 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00000 screenA213700Boundary04096 screenA213700Rows00000_04096 :=
  screenA213700Block00000_02048.append screenA213700Block02048_04096

def screenA213700Rows04096_05120 : List CellEndpoint := screenA213700Rows04096_04608++screenA213700Rows04608_05120
theorem screenA213700Block04096_05120 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04096 screenA213700Boundary05120 screenA213700Rows04096_05120 :=
  screenA213700Block04096_04608.append screenA213700Block04608_05120

def screenA213700Rows05120_06144 : List CellEndpoint := screenA213700Rows05120_05632++screenA213700Rows05632_06144
theorem screenA213700Block05120_06144 : GridCertificateBlock screenA213700Parameters screenA213700Boundary05120 screenA213700Boundary06144 screenA213700Rows05120_06144 :=
  screenA213700Block05120_05632.append screenA213700Block05632_06144

def screenA213700Rows04096_06144 : List CellEndpoint := screenA213700Rows04096_05120++screenA213700Rows05120_06144
theorem screenA213700Block04096_06144 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04096 screenA213700Boundary06144 screenA213700Rows04096_06144 :=
  screenA213700Block04096_05120.append screenA213700Block05120_06144

def screenA213700Rows06144_07168 : List CellEndpoint := screenA213700Rows06144_06656++screenA213700Rows06656_07168
theorem screenA213700Block06144_07168 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06144 screenA213700Boundary07168 screenA213700Rows06144_07168 :=
  screenA213700Block06144_06656.append screenA213700Block06656_07168

def screenA213700Rows07168_08192 : List CellEndpoint := screenA213700Rows07168_07680++screenA213700Rows07680_08192
theorem screenA213700Block07168_08192 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07168 screenA213700Boundary08192 screenA213700Rows07168_08192 :=
  screenA213700Block07168_07680.append screenA213700Block07680_08192

def screenA213700Rows06144_08192 : List CellEndpoint := screenA213700Rows06144_07168++screenA213700Rows07168_08192
theorem screenA213700Block06144_08192 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06144 screenA213700Boundary08192 screenA213700Rows06144_08192 :=
  screenA213700Block06144_07168.append screenA213700Block07168_08192

def screenA213700Rows04096_08192 : List CellEndpoint := screenA213700Rows04096_06144++screenA213700Rows06144_08192
theorem screenA213700Block04096_08192 : GridCertificateBlock screenA213700Parameters screenA213700Boundary04096 screenA213700Boundary08192 screenA213700Rows04096_08192 :=
  screenA213700Block04096_06144.append screenA213700Block06144_08192

def screenA213700Rows00000_08192 : List CellEndpoint := screenA213700Rows00000_04096++screenA213700Rows04096_08192
theorem screenA213700Block00000_08192 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00000 screenA213700Boundary08192 screenA213700Rows00000_08192 :=
  screenA213700Block00000_04096.append screenA213700Block04096_08192

def screenA213700Rows08192_09216 : List CellEndpoint := screenA213700Rows08192_08704++screenA213700Rows08704_09216
theorem screenA213700Block08192_09216 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08192 screenA213700Boundary09216 screenA213700Rows08192_09216 :=
  screenA213700Block08192_08704.append screenA213700Block08704_09216

def screenA213700Rows09216_10240 : List CellEndpoint := screenA213700Rows09216_09728++screenA213700Rows09728_10240
theorem screenA213700Block09216_10240 : GridCertificateBlock screenA213700Parameters screenA213700Boundary09216 screenA213700Boundary10240 screenA213700Rows09216_10240 :=
  screenA213700Block09216_09728.append screenA213700Block09728_10240

def screenA213700Rows08192_10240 : List CellEndpoint := screenA213700Rows08192_09216++screenA213700Rows09216_10240
theorem screenA213700Block08192_10240 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08192 screenA213700Boundary10240 screenA213700Rows08192_10240 :=
  screenA213700Block08192_09216.append screenA213700Block09216_10240

def screenA213700Rows10240_11264 : List CellEndpoint := screenA213700Rows10240_10752++screenA213700Rows10752_11264
theorem screenA213700Block10240_11264 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10240 screenA213700Boundary11264 screenA213700Rows10240_11264 :=
  screenA213700Block10240_10752.append screenA213700Block10752_11264

def screenA213700Rows11264_12288 : List CellEndpoint := screenA213700Rows11264_11776++screenA213700Rows11776_12288
theorem screenA213700Block11264_12288 : GridCertificateBlock screenA213700Parameters screenA213700Boundary11264 screenA213700Boundary12288 screenA213700Rows11264_12288 :=
  screenA213700Block11264_11776.append screenA213700Block11776_12288

def screenA213700Rows10240_12288 : List CellEndpoint := screenA213700Rows10240_11264++screenA213700Rows11264_12288
theorem screenA213700Block10240_12288 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10240 screenA213700Boundary12288 screenA213700Rows10240_12288 :=
  screenA213700Block10240_11264.append screenA213700Block11264_12288

def screenA213700Rows08192_12288 : List CellEndpoint := screenA213700Rows08192_10240++screenA213700Rows10240_12288
theorem screenA213700Block08192_12288 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08192 screenA213700Boundary12288 screenA213700Rows08192_12288 :=
  screenA213700Block08192_10240.append screenA213700Block10240_12288

def screenA213700Rows12288_13312 : List CellEndpoint := screenA213700Rows12288_12800++screenA213700Rows12800_13312
theorem screenA213700Block12288_13312 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12288 screenA213700Boundary13312 screenA213700Rows12288_13312 :=
  screenA213700Block12288_12800.append screenA213700Block12800_13312

def screenA213700Rows13312_14336 : List CellEndpoint := screenA213700Rows13312_13824++screenA213700Rows13824_14336
theorem screenA213700Block13312_14336 : GridCertificateBlock screenA213700Parameters screenA213700Boundary13312 screenA213700Boundary14336 screenA213700Rows13312_14336 :=
  screenA213700Block13312_13824.append screenA213700Block13824_14336

def screenA213700Rows12288_14336 : List CellEndpoint := screenA213700Rows12288_13312++screenA213700Rows13312_14336
theorem screenA213700Block12288_14336 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12288 screenA213700Boundary14336 screenA213700Rows12288_14336 :=
  screenA213700Block12288_13312.append screenA213700Block13312_14336

def screenA213700Rows14336_15360 : List CellEndpoint := screenA213700Rows14336_14848++screenA213700Rows14848_15360
theorem screenA213700Block14336_15360 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14336 screenA213700Boundary15360 screenA213700Rows14336_15360 :=
  screenA213700Block14336_14848.append screenA213700Block14848_15360

def screenA213700Rows15360_16384 : List CellEndpoint := screenA213700Rows15360_15872++screenA213700Rows15872_16384
theorem screenA213700Block15360_16384 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15360 screenA213700Boundary16384 screenA213700Rows15360_16384 :=
  screenA213700Block15360_15872.append screenA213700Block15872_16384

def screenA213700Rows14336_16384 : List CellEndpoint := screenA213700Rows14336_15360++screenA213700Rows15360_16384
theorem screenA213700Block14336_16384 : GridCertificateBlock screenA213700Parameters screenA213700Boundary14336 screenA213700Boundary16384 screenA213700Rows14336_16384 :=
  screenA213700Block14336_15360.append screenA213700Block15360_16384

def screenA213700Rows12288_16384 : List CellEndpoint := screenA213700Rows12288_14336++screenA213700Rows14336_16384
theorem screenA213700Block12288_16384 : GridCertificateBlock screenA213700Parameters screenA213700Boundary12288 screenA213700Boundary16384 screenA213700Rows12288_16384 :=
  screenA213700Block12288_14336.append screenA213700Block14336_16384

def screenA213700Rows08192_16384 : List CellEndpoint := screenA213700Rows08192_12288++screenA213700Rows12288_16384
theorem screenA213700Block08192_16384 : GridCertificateBlock screenA213700Parameters screenA213700Boundary08192 screenA213700Boundary16384 screenA213700Rows08192_16384 :=
  screenA213700Block08192_12288.append screenA213700Block12288_16384

def screenA213700Rows00000_16384 : List CellEndpoint := screenA213700Rows00000_08192++screenA213700Rows08192_16384
theorem screenA213700Block00000_16384 : GridCertificateBlock screenA213700Parameters screenA213700Boundary00000 screenA213700Boundary16384 screenA213700Rows00000_16384 :=
  screenA213700Block00000_08192.append screenA213700Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenA213700Length : screenA213700Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenA213700Block00000_16384 rfl rfl
theorem screenA213700Cells : checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 0 screenA213700Rows00000_16384 = true :=
  screenA213700Block00000_16384.quantiles
theorem screenA213700Meta : checkEndpointMeta 3396843359323750000 ⟨8000000,8000000⟩ 0 screenA213700Rows00000_16384 = true :=
  screenA213700Block00000_16384.metadata
theorem screenA213700Moments : screenA213700Parameters.cutBounds.Block 165000 25
    (fastRoundedRows 165000 25 0 screenA213700Rows00000_16384) MomentAccumulator.empty
    screenA213700Boundary00000.lowSuffix screenA213700Boundary16384.highPrefix MomentAccumulator.empty :=
  screenA213700Block00000_16384.moments

end V8.RealModel.ScreenGrid
