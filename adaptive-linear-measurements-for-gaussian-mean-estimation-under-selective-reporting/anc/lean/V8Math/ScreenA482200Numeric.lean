import V8Math.ScreenA482200Data00000
import V8Math.ScreenA482200Data00512
import V8Math.ScreenA482200Data01024
import V8Math.ScreenA482200Data01536
import V8Math.ScreenA482200Data02048
import V8Math.ScreenA482200Data02560
import V8Math.ScreenA482200Data03072
import V8Math.ScreenA482200Data03584
import V8Math.ScreenA482200Data04096
import V8Math.ScreenA482200Data04608
import V8Math.ScreenA482200Data05120
import V8Math.ScreenA482200Data05632
import V8Math.ScreenA482200Data06144
import V8Math.ScreenA482200Data06656
import V8Math.ScreenA482200Data07168
import V8Math.ScreenA482200Data07680
import V8Math.ScreenA482200Data08192
import V8Math.ScreenA482200Data08704
import V8Math.ScreenA482200Data09216
import V8Math.ScreenA482200Data09728
import V8Math.ScreenA482200Data10240
import V8Math.ScreenA482200Data10752
import V8Math.ScreenA482200Data11264
import V8Math.ScreenA482200Data11776
import V8Math.ScreenA482200Data12288
import V8Math.ScreenA482200Data12800
import V8Math.ScreenA482200Data13312
import V8Math.ScreenA482200Data13824
import V8Math.ScreenA482200Data14336
import V8Math.ScreenA482200Data14848
import V8Math.ScreenA482200Data15360
import V8Math.ScreenA482200Data15872

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA482200Rows00000_01024 : List CellEndpoint := screenA482200Rows00000_00512++screenA482200Rows00512_01024
theorem screenA482200Block00000_01024 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00000 screenA482200Boundary01024 screenA482200Rows00000_01024 :=
  screenA482200Block00000_00512.append screenA482200Block00512_01024

def screenA482200Rows01024_02048 : List CellEndpoint := screenA482200Rows01024_01536++screenA482200Rows01536_02048
theorem screenA482200Block01024_02048 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01024 screenA482200Boundary02048 screenA482200Rows01024_02048 :=
  screenA482200Block01024_01536.append screenA482200Block01536_02048

def screenA482200Rows00000_02048 : List CellEndpoint := screenA482200Rows00000_01024++screenA482200Rows01024_02048
theorem screenA482200Block00000_02048 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00000 screenA482200Boundary02048 screenA482200Rows00000_02048 :=
  screenA482200Block00000_01024.append screenA482200Block01024_02048

def screenA482200Rows02048_03072 : List CellEndpoint := screenA482200Rows02048_02560++screenA482200Rows02560_03072
theorem screenA482200Block02048_03072 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02048 screenA482200Boundary03072 screenA482200Rows02048_03072 :=
  screenA482200Block02048_02560.append screenA482200Block02560_03072

def screenA482200Rows03072_04096 : List CellEndpoint := screenA482200Rows03072_03584++screenA482200Rows03584_04096
theorem screenA482200Block03072_04096 : GridCertificateBlock screenA482200Parameters screenA482200Boundary03072 screenA482200Boundary04096 screenA482200Rows03072_04096 :=
  screenA482200Block03072_03584.append screenA482200Block03584_04096

def screenA482200Rows02048_04096 : List CellEndpoint := screenA482200Rows02048_03072++screenA482200Rows03072_04096
theorem screenA482200Block02048_04096 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02048 screenA482200Boundary04096 screenA482200Rows02048_04096 :=
  screenA482200Block02048_03072.append screenA482200Block03072_04096

def screenA482200Rows00000_04096 : List CellEndpoint := screenA482200Rows00000_02048++screenA482200Rows02048_04096
theorem screenA482200Block00000_04096 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00000 screenA482200Boundary04096 screenA482200Rows00000_04096 :=
  screenA482200Block00000_02048.append screenA482200Block02048_04096

def screenA482200Rows04096_05120 : List CellEndpoint := screenA482200Rows04096_04608++screenA482200Rows04608_05120
theorem screenA482200Block04096_05120 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04096 screenA482200Boundary05120 screenA482200Rows04096_05120 :=
  screenA482200Block04096_04608.append screenA482200Block04608_05120

def screenA482200Rows05120_06144 : List CellEndpoint := screenA482200Rows05120_05632++screenA482200Rows05632_06144
theorem screenA482200Block05120_06144 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05120 screenA482200Boundary06144 screenA482200Rows05120_06144 :=
  screenA482200Block05120_05632.append screenA482200Block05632_06144

def screenA482200Rows04096_06144 : List CellEndpoint := screenA482200Rows04096_05120++screenA482200Rows05120_06144
theorem screenA482200Block04096_06144 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04096 screenA482200Boundary06144 screenA482200Rows04096_06144 :=
  screenA482200Block04096_05120.append screenA482200Block05120_06144

def screenA482200Rows06144_07168 : List CellEndpoint := screenA482200Rows06144_06656++screenA482200Rows06656_07168
theorem screenA482200Block06144_07168 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06144 screenA482200Boundary07168 screenA482200Rows06144_07168 :=
  screenA482200Block06144_06656.append screenA482200Block06656_07168

def screenA482200Rows07168_08192 : List CellEndpoint := screenA482200Rows07168_07680++screenA482200Rows07680_08192
theorem screenA482200Block07168_08192 : GridCertificateBlock screenA482200Parameters screenA482200Boundary07168 screenA482200Boundary08192 screenA482200Rows07168_08192 :=
  screenA482200Block07168_07680.append screenA482200Block07680_08192

def screenA482200Rows06144_08192 : List CellEndpoint := screenA482200Rows06144_07168++screenA482200Rows07168_08192
theorem screenA482200Block06144_08192 : GridCertificateBlock screenA482200Parameters screenA482200Boundary06144 screenA482200Boundary08192 screenA482200Rows06144_08192 :=
  screenA482200Block06144_07168.append screenA482200Block07168_08192

def screenA482200Rows04096_08192 : List CellEndpoint := screenA482200Rows04096_06144++screenA482200Rows06144_08192
theorem screenA482200Block04096_08192 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04096 screenA482200Boundary08192 screenA482200Rows04096_08192 :=
  screenA482200Block04096_06144.append screenA482200Block06144_08192

def screenA482200Rows00000_08192 : List CellEndpoint := screenA482200Rows00000_04096++screenA482200Rows04096_08192
theorem screenA482200Block00000_08192 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00000 screenA482200Boundary08192 screenA482200Rows00000_08192 :=
  screenA482200Block00000_04096.append screenA482200Block04096_08192

def screenA482200Rows08192_09216 : List CellEndpoint := screenA482200Rows08192_08704++screenA482200Rows08704_09216
theorem screenA482200Block08192_09216 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08192 screenA482200Boundary09216 screenA482200Rows08192_09216 :=
  screenA482200Block08192_08704.append screenA482200Block08704_09216

def screenA482200Rows09216_10240 : List CellEndpoint := screenA482200Rows09216_09728++screenA482200Rows09728_10240
theorem screenA482200Block09216_10240 : GridCertificateBlock screenA482200Parameters screenA482200Boundary09216 screenA482200Boundary10240 screenA482200Rows09216_10240 :=
  screenA482200Block09216_09728.append screenA482200Block09728_10240

def screenA482200Rows08192_10240 : List CellEndpoint := screenA482200Rows08192_09216++screenA482200Rows09216_10240
theorem screenA482200Block08192_10240 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08192 screenA482200Boundary10240 screenA482200Rows08192_10240 :=
  screenA482200Block08192_09216.append screenA482200Block09216_10240

def screenA482200Rows10240_11264 : List CellEndpoint := screenA482200Rows10240_10752++screenA482200Rows10752_11264
theorem screenA482200Block10240_11264 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10240 screenA482200Boundary11264 screenA482200Rows10240_11264 :=
  screenA482200Block10240_10752.append screenA482200Block10752_11264

def screenA482200Rows11264_12288 : List CellEndpoint := screenA482200Rows11264_11776++screenA482200Rows11776_12288
theorem screenA482200Block11264_12288 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11264 screenA482200Boundary12288 screenA482200Rows11264_12288 :=
  screenA482200Block11264_11776.append screenA482200Block11776_12288

def screenA482200Rows10240_12288 : List CellEndpoint := screenA482200Rows10240_11264++screenA482200Rows11264_12288
theorem screenA482200Block10240_12288 : GridCertificateBlock screenA482200Parameters screenA482200Boundary10240 screenA482200Boundary12288 screenA482200Rows10240_12288 :=
  screenA482200Block10240_11264.append screenA482200Block11264_12288

def screenA482200Rows08192_12288 : List CellEndpoint := screenA482200Rows08192_10240++screenA482200Rows10240_12288
theorem screenA482200Block08192_12288 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08192 screenA482200Boundary12288 screenA482200Rows08192_12288 :=
  screenA482200Block08192_10240.append screenA482200Block10240_12288

def screenA482200Rows12288_13312 : List CellEndpoint := screenA482200Rows12288_12800++screenA482200Rows12800_13312
theorem screenA482200Block12288_13312 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12288 screenA482200Boundary13312 screenA482200Rows12288_13312 :=
  screenA482200Block12288_12800.append screenA482200Block12800_13312

def screenA482200Rows13312_14336 : List CellEndpoint := screenA482200Rows13312_13824++screenA482200Rows13824_14336
theorem screenA482200Block13312_14336 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13312 screenA482200Boundary14336 screenA482200Rows13312_14336 :=
  screenA482200Block13312_13824.append screenA482200Block13824_14336

def screenA482200Rows12288_14336 : List CellEndpoint := screenA482200Rows12288_13312++screenA482200Rows13312_14336
theorem screenA482200Block12288_14336 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12288 screenA482200Boundary14336 screenA482200Rows12288_14336 :=
  screenA482200Block12288_13312.append screenA482200Block13312_14336

def screenA482200Rows14336_15360 : List CellEndpoint := screenA482200Rows14336_14848++screenA482200Rows14848_15360
theorem screenA482200Block14336_15360 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14336 screenA482200Boundary15360 screenA482200Rows14336_15360 :=
  screenA482200Block14336_14848.append screenA482200Block14848_15360

def screenA482200Rows15360_16384 : List CellEndpoint := screenA482200Rows15360_15872++screenA482200Rows15872_16384
theorem screenA482200Block15360_16384 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15360 screenA482200Boundary16384 screenA482200Rows15360_16384 :=
  screenA482200Block15360_15872.append screenA482200Block15872_16384

def screenA482200Rows14336_16384 : List CellEndpoint := screenA482200Rows14336_15360++screenA482200Rows15360_16384
theorem screenA482200Block14336_16384 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14336 screenA482200Boundary16384 screenA482200Rows14336_16384 :=
  screenA482200Block14336_15360.append screenA482200Block15360_16384

def screenA482200Rows12288_16384 : List CellEndpoint := screenA482200Rows12288_14336++screenA482200Rows14336_16384
theorem screenA482200Block12288_16384 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12288 screenA482200Boundary16384 screenA482200Rows12288_16384 :=
  screenA482200Block12288_14336.append screenA482200Block14336_16384

def screenA482200Rows08192_16384 : List CellEndpoint := screenA482200Rows08192_12288++screenA482200Rows12288_16384
theorem screenA482200Block08192_16384 : GridCertificateBlock screenA482200Parameters screenA482200Boundary08192 screenA482200Boundary16384 screenA482200Rows08192_16384 :=
  screenA482200Block08192_12288.append screenA482200Block12288_16384

def screenA482200Rows00000_16384 : List CellEndpoint := screenA482200Rows00000_08192++screenA482200Rows08192_16384
theorem screenA482200Block00000_16384 : GridCertificateBlock screenA482200Parameters screenA482200Boundary00000 screenA482200Boundary16384 screenA482200Rows00000_16384 :=
  screenA482200Block00000_08192.append screenA482200Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenA482200Length : screenA482200Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenA482200Block00000_16384 rfl rfl
theorem screenA482200Cells : checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 0 screenA482200Rows00000_16384 = true :=
  screenA482200Block00000_16384.quantiles
theorem screenA482200Meta : checkEndpointMeta 3180196957729330000 ⟨8000000,8000000⟩ 0 screenA482200Rows00000_16384 = true :=
  screenA482200Block00000_16384.metadata
theorem screenA482200Moments : screenA482200Parameters.cutBounds.Block 390000 28
    (fastRoundedRows 390000 28 0 screenA482200Rows00000_16384) MomentAccumulator.empty
    screenA482200Boundary00000.lowSuffix screenA482200Boundary16384.highPrefix MomentAccumulator.empty :=
  screenA482200Block00000_16384.moments

end V8.RealModel.ScreenGrid
