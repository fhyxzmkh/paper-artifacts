import V8Math.ScreenA175400Data00000
import V8Math.ScreenA175400Data00512
import V8Math.ScreenA175400Data01024
import V8Math.ScreenA175400Data01536
import V8Math.ScreenA175400Data02048
import V8Math.ScreenA175400Data02560
import V8Math.ScreenA175400Data03072
import V8Math.ScreenA175400Data03584
import V8Math.ScreenA175400Data04096
import V8Math.ScreenA175400Data04608
import V8Math.ScreenA175400Data05120
import V8Math.ScreenA175400Data05632
import V8Math.ScreenA175400Data06144
import V8Math.ScreenA175400Data06656
import V8Math.ScreenA175400Data07168
import V8Math.ScreenA175400Data07680
import V8Math.ScreenA175400Data08192
import V8Math.ScreenA175400Data08704
import V8Math.ScreenA175400Data09216
import V8Math.ScreenA175400Data09728
import V8Math.ScreenA175400Data10240
import V8Math.ScreenA175400Data10752
import V8Math.ScreenA175400Data11264
import V8Math.ScreenA175400Data11776
import V8Math.ScreenA175400Data12288
import V8Math.ScreenA175400Data12800
import V8Math.ScreenA175400Data13312
import V8Math.ScreenA175400Data13824
import V8Math.ScreenA175400Data14336
import V8Math.ScreenA175400Data14848
import V8Math.ScreenA175400Data15360
import V8Math.ScreenA175400Data15872

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA175400Rows00000_01024 : List CellEndpoint := screenA175400Rows00000_00512++screenA175400Rows00512_01024
theorem screenA175400Block00000_01024 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00000 screenA175400Boundary01024 screenA175400Rows00000_01024 :=
  screenA175400Block00000_00512.append screenA175400Block00512_01024

def screenA175400Rows01024_02048 : List CellEndpoint := screenA175400Rows01024_01536++screenA175400Rows01536_02048
theorem screenA175400Block01024_02048 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01024 screenA175400Boundary02048 screenA175400Rows01024_02048 :=
  screenA175400Block01024_01536.append screenA175400Block01536_02048

def screenA175400Rows00000_02048 : List CellEndpoint := screenA175400Rows00000_01024++screenA175400Rows01024_02048
theorem screenA175400Block00000_02048 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00000 screenA175400Boundary02048 screenA175400Rows00000_02048 :=
  screenA175400Block00000_01024.append screenA175400Block01024_02048

def screenA175400Rows02048_03072 : List CellEndpoint := screenA175400Rows02048_02560++screenA175400Rows02560_03072
theorem screenA175400Block02048_03072 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02048 screenA175400Boundary03072 screenA175400Rows02048_03072 :=
  screenA175400Block02048_02560.append screenA175400Block02560_03072

def screenA175400Rows03072_04096 : List CellEndpoint := screenA175400Rows03072_03584++screenA175400Rows03584_04096
theorem screenA175400Block03072_04096 : GridCertificateBlock screenA175400Parameters screenA175400Boundary03072 screenA175400Boundary04096 screenA175400Rows03072_04096 :=
  screenA175400Block03072_03584.append screenA175400Block03584_04096

def screenA175400Rows02048_04096 : List CellEndpoint := screenA175400Rows02048_03072++screenA175400Rows03072_04096
theorem screenA175400Block02048_04096 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02048 screenA175400Boundary04096 screenA175400Rows02048_04096 :=
  screenA175400Block02048_03072.append screenA175400Block03072_04096

def screenA175400Rows00000_04096 : List CellEndpoint := screenA175400Rows00000_02048++screenA175400Rows02048_04096
theorem screenA175400Block00000_04096 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00000 screenA175400Boundary04096 screenA175400Rows00000_04096 :=
  screenA175400Block00000_02048.append screenA175400Block02048_04096

def screenA175400Rows04096_05120 : List CellEndpoint := screenA175400Rows04096_04608++screenA175400Rows04608_05120
theorem screenA175400Block04096_05120 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04096 screenA175400Boundary05120 screenA175400Rows04096_05120 :=
  screenA175400Block04096_04608.append screenA175400Block04608_05120

def screenA175400Rows05120_06144 : List CellEndpoint := screenA175400Rows05120_05632++screenA175400Rows05632_06144
theorem screenA175400Block05120_06144 : GridCertificateBlock screenA175400Parameters screenA175400Boundary05120 screenA175400Boundary06144 screenA175400Rows05120_06144 :=
  screenA175400Block05120_05632.append screenA175400Block05632_06144

def screenA175400Rows04096_06144 : List CellEndpoint := screenA175400Rows04096_05120++screenA175400Rows05120_06144
theorem screenA175400Block04096_06144 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04096 screenA175400Boundary06144 screenA175400Rows04096_06144 :=
  screenA175400Block04096_05120.append screenA175400Block05120_06144

def screenA175400Rows06144_07168 : List CellEndpoint := screenA175400Rows06144_06656++screenA175400Rows06656_07168
theorem screenA175400Block06144_07168 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06144 screenA175400Boundary07168 screenA175400Rows06144_07168 :=
  screenA175400Block06144_06656.append screenA175400Block06656_07168

def screenA175400Rows07168_08192 : List CellEndpoint := screenA175400Rows07168_07680++screenA175400Rows07680_08192
theorem screenA175400Block07168_08192 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07168 screenA175400Boundary08192 screenA175400Rows07168_08192 :=
  screenA175400Block07168_07680.append screenA175400Block07680_08192

def screenA175400Rows06144_08192 : List CellEndpoint := screenA175400Rows06144_07168++screenA175400Rows07168_08192
theorem screenA175400Block06144_08192 : GridCertificateBlock screenA175400Parameters screenA175400Boundary06144 screenA175400Boundary08192 screenA175400Rows06144_08192 :=
  screenA175400Block06144_07168.append screenA175400Block07168_08192

def screenA175400Rows04096_08192 : List CellEndpoint := screenA175400Rows04096_06144++screenA175400Rows06144_08192
theorem screenA175400Block04096_08192 : GridCertificateBlock screenA175400Parameters screenA175400Boundary04096 screenA175400Boundary08192 screenA175400Rows04096_08192 :=
  screenA175400Block04096_06144.append screenA175400Block06144_08192

def screenA175400Rows00000_08192 : List CellEndpoint := screenA175400Rows00000_04096++screenA175400Rows04096_08192
theorem screenA175400Block00000_08192 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00000 screenA175400Boundary08192 screenA175400Rows00000_08192 :=
  screenA175400Block00000_04096.append screenA175400Block04096_08192

def screenA175400Rows08192_09216 : List CellEndpoint := screenA175400Rows08192_08704++screenA175400Rows08704_09216
theorem screenA175400Block08192_09216 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08192 screenA175400Boundary09216 screenA175400Rows08192_09216 :=
  screenA175400Block08192_08704.append screenA175400Block08704_09216

def screenA175400Rows09216_10240 : List CellEndpoint := screenA175400Rows09216_09728++screenA175400Rows09728_10240
theorem screenA175400Block09216_10240 : GridCertificateBlock screenA175400Parameters screenA175400Boundary09216 screenA175400Boundary10240 screenA175400Rows09216_10240 :=
  screenA175400Block09216_09728.append screenA175400Block09728_10240

def screenA175400Rows08192_10240 : List CellEndpoint := screenA175400Rows08192_09216++screenA175400Rows09216_10240
theorem screenA175400Block08192_10240 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08192 screenA175400Boundary10240 screenA175400Rows08192_10240 :=
  screenA175400Block08192_09216.append screenA175400Block09216_10240

def screenA175400Rows10240_11264 : List CellEndpoint := screenA175400Rows10240_10752++screenA175400Rows10752_11264
theorem screenA175400Block10240_11264 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10240 screenA175400Boundary11264 screenA175400Rows10240_11264 :=
  screenA175400Block10240_10752.append screenA175400Block10752_11264

def screenA175400Rows11264_12288 : List CellEndpoint := screenA175400Rows11264_11776++screenA175400Rows11776_12288
theorem screenA175400Block11264_12288 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11264 screenA175400Boundary12288 screenA175400Rows11264_12288 :=
  screenA175400Block11264_11776.append screenA175400Block11776_12288

def screenA175400Rows10240_12288 : List CellEndpoint := screenA175400Rows10240_11264++screenA175400Rows11264_12288
theorem screenA175400Block10240_12288 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10240 screenA175400Boundary12288 screenA175400Rows10240_12288 :=
  screenA175400Block10240_11264.append screenA175400Block11264_12288

def screenA175400Rows08192_12288 : List CellEndpoint := screenA175400Rows08192_10240++screenA175400Rows10240_12288
theorem screenA175400Block08192_12288 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08192 screenA175400Boundary12288 screenA175400Rows08192_12288 :=
  screenA175400Block08192_10240.append screenA175400Block10240_12288

def screenA175400Rows12288_13312 : List CellEndpoint := screenA175400Rows12288_12800++screenA175400Rows12800_13312
theorem screenA175400Block12288_13312 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12288 screenA175400Boundary13312 screenA175400Rows12288_13312 :=
  screenA175400Block12288_12800.append screenA175400Block12800_13312

def screenA175400Rows13312_14336 : List CellEndpoint := screenA175400Rows13312_13824++screenA175400Rows13824_14336
theorem screenA175400Block13312_14336 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13312 screenA175400Boundary14336 screenA175400Rows13312_14336 :=
  screenA175400Block13312_13824.append screenA175400Block13824_14336

def screenA175400Rows12288_14336 : List CellEndpoint := screenA175400Rows12288_13312++screenA175400Rows13312_14336
theorem screenA175400Block12288_14336 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12288 screenA175400Boundary14336 screenA175400Rows12288_14336 :=
  screenA175400Block12288_13312.append screenA175400Block13312_14336

def screenA175400Rows14336_15360 : List CellEndpoint := screenA175400Rows14336_14848++screenA175400Rows14848_15360
theorem screenA175400Block14336_15360 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14336 screenA175400Boundary15360 screenA175400Rows14336_15360 :=
  screenA175400Block14336_14848.append screenA175400Block14848_15360

def screenA175400Rows15360_16384 : List CellEndpoint := screenA175400Rows15360_15872++screenA175400Rows15872_16384
theorem screenA175400Block15360_16384 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15360 screenA175400Boundary16384 screenA175400Rows15360_16384 :=
  screenA175400Block15360_15872.append screenA175400Block15872_16384

def screenA175400Rows14336_16384 : List CellEndpoint := screenA175400Rows14336_15360++screenA175400Rows15360_16384
theorem screenA175400Block14336_16384 : GridCertificateBlock screenA175400Parameters screenA175400Boundary14336 screenA175400Boundary16384 screenA175400Rows14336_16384 :=
  screenA175400Block14336_15360.append screenA175400Block15360_16384

def screenA175400Rows12288_16384 : List CellEndpoint := screenA175400Rows12288_14336++screenA175400Rows14336_16384
theorem screenA175400Block12288_16384 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12288 screenA175400Boundary16384 screenA175400Rows12288_16384 :=
  screenA175400Block12288_14336.append screenA175400Block14336_16384

def screenA175400Rows08192_16384 : List CellEndpoint := screenA175400Rows08192_12288++screenA175400Rows12288_16384
theorem screenA175400Block08192_16384 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08192 screenA175400Boundary16384 screenA175400Rows08192_16384 :=
  screenA175400Block08192_12288.append screenA175400Block12288_16384

def screenA175400Rows00000_16384 : List CellEndpoint := screenA175400Rows00000_08192++screenA175400Rows08192_16384
theorem screenA175400Block00000_16384 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00000 screenA175400Boundary16384 screenA175400Rows00000_16384 :=
  screenA175400Block00000_08192.append screenA175400Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenA175400Length : screenA175400Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenA175400Block00000_16384 rfl rfl
theorem screenA175400Cells : checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 0 screenA175400Rows00000_16384 = true :=
  screenA175400Block00000_16384.quantiles
theorem screenA175400Meta : checkEndpointMeta 3456958494744860000 ⟨8000000,8000000⟩ 0 screenA175400Rows00000_16384 = true :=
  screenA175400Block00000_16384.metadata
theorem screenA175400Moments : screenA175400Parameters.cutBounds.Block 134000 24
    (fastRoundedRows 134000 24 0 screenA175400Rows00000_16384) MomentAccumulator.empty
    screenA175400Boundary00000.lowSuffix screenA175400Boundary16384.highPrefix MomentAccumulator.empty :=
  screenA175400Block00000_16384.moments

end V8.RealModel.ScreenGrid
