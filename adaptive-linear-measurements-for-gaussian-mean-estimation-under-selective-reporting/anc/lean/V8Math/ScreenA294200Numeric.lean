import V8Math.ScreenA294200Data00000
import V8Math.ScreenA294200Data00512
import V8Math.ScreenA294200Data01024
import V8Math.ScreenA294200Data01536
import V8Math.ScreenA294200Data02048
import V8Math.ScreenA294200Data02560
import V8Math.ScreenA294200Data03072
import V8Math.ScreenA294200Data03584
import V8Math.ScreenA294200Data04096
import V8Math.ScreenA294200Data04608
import V8Math.ScreenA294200Data05120
import V8Math.ScreenA294200Data05632
import V8Math.ScreenA294200Data06144
import V8Math.ScreenA294200Data06656
import V8Math.ScreenA294200Data07168
import V8Math.ScreenA294200Data07680
import V8Math.ScreenA294200Data08192
import V8Math.ScreenA294200Data08704
import V8Math.ScreenA294200Data09216
import V8Math.ScreenA294200Data09728
import V8Math.ScreenA294200Data10240
import V8Math.ScreenA294200Data10752
import V8Math.ScreenA294200Data11264
import V8Math.ScreenA294200Data11776
import V8Math.ScreenA294200Data12288
import V8Math.ScreenA294200Data12800
import V8Math.ScreenA294200Data13312
import V8Math.ScreenA294200Data13824
import V8Math.ScreenA294200Data14336
import V8Math.ScreenA294200Data14848
import V8Math.ScreenA294200Data15360
import V8Math.ScreenA294200Data15872

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA294200Rows00000_01024 : List CellEndpoint := screenA294200Rows00000_00512++screenA294200Rows00512_01024
theorem screenA294200Block00000_01024 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00000 screenA294200Boundary01024 screenA294200Rows00000_01024 :=
  screenA294200Block00000_00512.append screenA294200Block00512_01024

def screenA294200Rows01024_02048 : List CellEndpoint := screenA294200Rows01024_01536++screenA294200Rows01536_02048
theorem screenA294200Block01024_02048 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01024 screenA294200Boundary02048 screenA294200Rows01024_02048 :=
  screenA294200Block01024_01536.append screenA294200Block01536_02048

def screenA294200Rows00000_02048 : List CellEndpoint := screenA294200Rows00000_01024++screenA294200Rows01024_02048
theorem screenA294200Block00000_02048 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00000 screenA294200Boundary02048 screenA294200Rows00000_02048 :=
  screenA294200Block00000_01024.append screenA294200Block01024_02048

def screenA294200Rows02048_03072 : List CellEndpoint := screenA294200Rows02048_02560++screenA294200Rows02560_03072
theorem screenA294200Block02048_03072 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02048 screenA294200Boundary03072 screenA294200Rows02048_03072 :=
  screenA294200Block02048_02560.append screenA294200Block02560_03072

def screenA294200Rows03072_04096 : List CellEndpoint := screenA294200Rows03072_03584++screenA294200Rows03584_04096
theorem screenA294200Block03072_04096 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03072 screenA294200Boundary04096 screenA294200Rows03072_04096 :=
  screenA294200Block03072_03584.append screenA294200Block03584_04096

def screenA294200Rows02048_04096 : List CellEndpoint := screenA294200Rows02048_03072++screenA294200Rows03072_04096
theorem screenA294200Block02048_04096 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02048 screenA294200Boundary04096 screenA294200Rows02048_04096 :=
  screenA294200Block02048_03072.append screenA294200Block03072_04096

def screenA294200Rows00000_04096 : List CellEndpoint := screenA294200Rows00000_02048++screenA294200Rows02048_04096
theorem screenA294200Block00000_04096 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00000 screenA294200Boundary04096 screenA294200Rows00000_04096 :=
  screenA294200Block00000_02048.append screenA294200Block02048_04096

def screenA294200Rows04096_05120 : List CellEndpoint := screenA294200Rows04096_04608++screenA294200Rows04608_05120
theorem screenA294200Block04096_05120 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04096 screenA294200Boundary05120 screenA294200Rows04096_05120 :=
  screenA294200Block04096_04608.append screenA294200Block04608_05120

def screenA294200Rows05120_06144 : List CellEndpoint := screenA294200Rows05120_05632++screenA294200Rows05632_06144
theorem screenA294200Block05120_06144 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05120 screenA294200Boundary06144 screenA294200Rows05120_06144 :=
  screenA294200Block05120_05632.append screenA294200Block05632_06144

def screenA294200Rows04096_06144 : List CellEndpoint := screenA294200Rows04096_05120++screenA294200Rows05120_06144
theorem screenA294200Block04096_06144 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04096 screenA294200Boundary06144 screenA294200Rows04096_06144 :=
  screenA294200Block04096_05120.append screenA294200Block05120_06144

def screenA294200Rows06144_07168 : List CellEndpoint := screenA294200Rows06144_06656++screenA294200Rows06656_07168
theorem screenA294200Block06144_07168 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06144 screenA294200Boundary07168 screenA294200Rows06144_07168 :=
  screenA294200Block06144_06656.append screenA294200Block06656_07168

def screenA294200Rows07168_08192 : List CellEndpoint := screenA294200Rows07168_07680++screenA294200Rows07680_08192
theorem screenA294200Block07168_08192 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07168 screenA294200Boundary08192 screenA294200Rows07168_08192 :=
  screenA294200Block07168_07680.append screenA294200Block07680_08192

def screenA294200Rows06144_08192 : List CellEndpoint := screenA294200Rows06144_07168++screenA294200Rows07168_08192
theorem screenA294200Block06144_08192 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06144 screenA294200Boundary08192 screenA294200Rows06144_08192 :=
  screenA294200Block06144_07168.append screenA294200Block07168_08192

def screenA294200Rows04096_08192 : List CellEndpoint := screenA294200Rows04096_06144++screenA294200Rows06144_08192
theorem screenA294200Block04096_08192 : GridCertificateBlock screenA294200Parameters screenA294200Boundary04096 screenA294200Boundary08192 screenA294200Rows04096_08192 :=
  screenA294200Block04096_06144.append screenA294200Block06144_08192

def screenA294200Rows00000_08192 : List CellEndpoint := screenA294200Rows00000_04096++screenA294200Rows04096_08192
theorem screenA294200Block00000_08192 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00000 screenA294200Boundary08192 screenA294200Rows00000_08192 :=
  screenA294200Block00000_04096.append screenA294200Block04096_08192

def screenA294200Rows08192_09216 : List CellEndpoint := screenA294200Rows08192_08704++screenA294200Rows08704_09216
theorem screenA294200Block08192_09216 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08192 screenA294200Boundary09216 screenA294200Rows08192_09216 :=
  screenA294200Block08192_08704.append screenA294200Block08704_09216

def screenA294200Rows09216_10240 : List CellEndpoint := screenA294200Rows09216_09728++screenA294200Rows09728_10240
theorem screenA294200Block09216_10240 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09216 screenA294200Boundary10240 screenA294200Rows09216_10240 :=
  screenA294200Block09216_09728.append screenA294200Block09728_10240

def screenA294200Rows08192_10240 : List CellEndpoint := screenA294200Rows08192_09216++screenA294200Rows09216_10240
theorem screenA294200Block08192_10240 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08192 screenA294200Boundary10240 screenA294200Rows08192_10240 :=
  screenA294200Block08192_09216.append screenA294200Block09216_10240

def screenA294200Rows10240_11264 : List CellEndpoint := screenA294200Rows10240_10752++screenA294200Rows10752_11264
theorem screenA294200Block10240_11264 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10240 screenA294200Boundary11264 screenA294200Rows10240_11264 :=
  screenA294200Block10240_10752.append screenA294200Block10752_11264

def screenA294200Rows11264_12288 : List CellEndpoint := screenA294200Rows11264_11776++screenA294200Rows11776_12288
theorem screenA294200Block11264_12288 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11264 screenA294200Boundary12288 screenA294200Rows11264_12288 :=
  screenA294200Block11264_11776.append screenA294200Block11776_12288

def screenA294200Rows10240_12288 : List CellEndpoint := screenA294200Rows10240_11264++screenA294200Rows11264_12288
theorem screenA294200Block10240_12288 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10240 screenA294200Boundary12288 screenA294200Rows10240_12288 :=
  screenA294200Block10240_11264.append screenA294200Block11264_12288

def screenA294200Rows08192_12288 : List CellEndpoint := screenA294200Rows08192_10240++screenA294200Rows10240_12288
theorem screenA294200Block08192_12288 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08192 screenA294200Boundary12288 screenA294200Rows08192_12288 :=
  screenA294200Block08192_10240.append screenA294200Block10240_12288

def screenA294200Rows12288_13312 : List CellEndpoint := screenA294200Rows12288_12800++screenA294200Rows12800_13312
theorem screenA294200Block12288_13312 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12288 screenA294200Boundary13312 screenA294200Rows12288_13312 :=
  screenA294200Block12288_12800.append screenA294200Block12800_13312

def screenA294200Rows13312_14336 : List CellEndpoint := screenA294200Rows13312_13824++screenA294200Rows13824_14336
theorem screenA294200Block13312_14336 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13312 screenA294200Boundary14336 screenA294200Rows13312_14336 :=
  screenA294200Block13312_13824.append screenA294200Block13824_14336

def screenA294200Rows12288_14336 : List CellEndpoint := screenA294200Rows12288_13312++screenA294200Rows13312_14336
theorem screenA294200Block12288_14336 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12288 screenA294200Boundary14336 screenA294200Rows12288_14336 :=
  screenA294200Block12288_13312.append screenA294200Block13312_14336

def screenA294200Rows14336_15360 : List CellEndpoint := screenA294200Rows14336_14848++screenA294200Rows14848_15360
theorem screenA294200Block14336_15360 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14336 screenA294200Boundary15360 screenA294200Rows14336_15360 :=
  screenA294200Block14336_14848.append screenA294200Block14848_15360

def screenA294200Rows15360_16384 : List CellEndpoint := screenA294200Rows15360_15872++screenA294200Rows15872_16384
theorem screenA294200Block15360_16384 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15360 screenA294200Boundary16384 screenA294200Rows15360_16384 :=
  screenA294200Block15360_15872.append screenA294200Block15872_16384

def screenA294200Rows14336_16384 : List CellEndpoint := screenA294200Rows14336_15360++screenA294200Rows15360_16384
theorem screenA294200Block14336_16384 : GridCertificateBlock screenA294200Parameters screenA294200Boundary14336 screenA294200Boundary16384 screenA294200Rows14336_16384 :=
  screenA294200Block14336_15360.append screenA294200Block15360_16384

def screenA294200Rows12288_16384 : List CellEndpoint := screenA294200Rows12288_14336++screenA294200Rows14336_16384
theorem screenA294200Block12288_16384 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12288 screenA294200Boundary16384 screenA294200Rows12288_16384 :=
  screenA294200Block12288_14336.append screenA294200Block14336_16384

def screenA294200Rows08192_16384 : List CellEndpoint := screenA294200Rows08192_12288++screenA294200Rows12288_16384
theorem screenA294200Block08192_16384 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08192 screenA294200Boundary16384 screenA294200Rows08192_16384 :=
  screenA294200Block08192_12288.append screenA294200Block12288_16384

def screenA294200Rows00000_16384 : List CellEndpoint := screenA294200Rows00000_08192++screenA294200Rows08192_16384
theorem screenA294200Block00000_16384 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00000 screenA294200Boundary16384 screenA294200Rows00000_16384 :=
  screenA294200Block00000_08192.append screenA294200Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenA294200Length : screenA294200Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenA294200Block00000_16384 rfl rfl
theorem screenA294200Cells : checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 0 screenA294200Rows00000_16384 = true :=
  screenA294200Block00000_16384.quantiles
theorem screenA294200Meta : checkEndpointMeta 3290399092032290000 ⟨8000000,8000000⟩ 0 screenA294200Rows00000_16384 = true :=
  screenA294200Block00000_16384.metadata
theorem screenA294200Moments : screenA294200Parameters.cutBounds.Block 230000 26
    (fastRoundedRows 230000 26 0 screenA294200Rows00000_16384) MomentAccumulator.empty
    screenA294200Boundary00000.lowSuffix screenA294200Boundary16384.highPrefix MomentAccumulator.empty :=
  screenA294200Block00000_16384.moments

end V8.RealModel.ScreenGrid
