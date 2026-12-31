import V8Math.ScreenA433200Data00000
import V8Math.ScreenA433200Data00512
import V8Math.ScreenA433200Data01024
import V8Math.ScreenA433200Data01536
import V8Math.ScreenA433200Data02048
import V8Math.ScreenA433200Data02560
import V8Math.ScreenA433200Data03072
import V8Math.ScreenA433200Data03584
import V8Math.ScreenA433200Data04096
import V8Math.ScreenA433200Data04608
import V8Math.ScreenA433200Data05120
import V8Math.ScreenA433200Data05632
import V8Math.ScreenA433200Data06144
import V8Math.ScreenA433200Data06656
import V8Math.ScreenA433200Data07168
import V8Math.ScreenA433200Data07680
import V8Math.ScreenA433200Data08192
import V8Math.ScreenA433200Data08704
import V8Math.ScreenA433200Data09216
import V8Math.ScreenA433200Data09728
import V8Math.ScreenA433200Data10240
import V8Math.ScreenA433200Data10752
import V8Math.ScreenA433200Data11264
import V8Math.ScreenA433200Data11776
import V8Math.ScreenA433200Data12288
import V8Math.ScreenA433200Data12800
import V8Math.ScreenA433200Data13312
import V8Math.ScreenA433200Data13824
import V8Math.ScreenA433200Data14336
import V8Math.ScreenA433200Data14848
import V8Math.ScreenA433200Data15360
import V8Math.ScreenA433200Data15872

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA433200Rows00000_01024 : List CellEndpoint := screenA433200Rows00000_00512++screenA433200Rows00512_01024
theorem screenA433200Block00000_01024 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00000 screenA433200Boundary01024 screenA433200Rows00000_01024 :=
  screenA433200Block00000_00512.append screenA433200Block00512_01024

def screenA433200Rows01024_02048 : List CellEndpoint := screenA433200Rows01024_01536++screenA433200Rows01536_02048
theorem screenA433200Block01024_02048 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01024 screenA433200Boundary02048 screenA433200Rows01024_02048 :=
  screenA433200Block01024_01536.append screenA433200Block01536_02048

def screenA433200Rows00000_02048 : List CellEndpoint := screenA433200Rows00000_01024++screenA433200Rows01024_02048
theorem screenA433200Block00000_02048 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00000 screenA433200Boundary02048 screenA433200Rows00000_02048 :=
  screenA433200Block00000_01024.append screenA433200Block01024_02048

def screenA433200Rows02048_03072 : List CellEndpoint := screenA433200Rows02048_02560++screenA433200Rows02560_03072
theorem screenA433200Block02048_03072 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02048 screenA433200Boundary03072 screenA433200Rows02048_03072 :=
  screenA433200Block02048_02560.append screenA433200Block02560_03072

def screenA433200Rows03072_04096 : List CellEndpoint := screenA433200Rows03072_03584++screenA433200Rows03584_04096
theorem screenA433200Block03072_04096 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03072 screenA433200Boundary04096 screenA433200Rows03072_04096 :=
  screenA433200Block03072_03584.append screenA433200Block03584_04096

def screenA433200Rows02048_04096 : List CellEndpoint := screenA433200Rows02048_03072++screenA433200Rows03072_04096
theorem screenA433200Block02048_04096 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02048 screenA433200Boundary04096 screenA433200Rows02048_04096 :=
  screenA433200Block02048_03072.append screenA433200Block03072_04096

def screenA433200Rows00000_04096 : List CellEndpoint := screenA433200Rows00000_02048++screenA433200Rows02048_04096
theorem screenA433200Block00000_04096 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00000 screenA433200Boundary04096 screenA433200Rows00000_04096 :=
  screenA433200Block00000_02048.append screenA433200Block02048_04096

def screenA433200Rows04096_05120 : List CellEndpoint := screenA433200Rows04096_04608++screenA433200Rows04608_05120
theorem screenA433200Block04096_05120 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04096 screenA433200Boundary05120 screenA433200Rows04096_05120 :=
  screenA433200Block04096_04608.append screenA433200Block04608_05120

def screenA433200Rows05120_06144 : List CellEndpoint := screenA433200Rows05120_05632++screenA433200Rows05632_06144
theorem screenA433200Block05120_06144 : GridCertificateBlock screenA433200Parameters screenA433200Boundary05120 screenA433200Boundary06144 screenA433200Rows05120_06144 :=
  screenA433200Block05120_05632.append screenA433200Block05632_06144

def screenA433200Rows04096_06144 : List CellEndpoint := screenA433200Rows04096_05120++screenA433200Rows05120_06144
theorem screenA433200Block04096_06144 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04096 screenA433200Boundary06144 screenA433200Rows04096_06144 :=
  screenA433200Block04096_05120.append screenA433200Block05120_06144

def screenA433200Rows06144_07168 : List CellEndpoint := screenA433200Rows06144_06656++screenA433200Rows06656_07168
theorem screenA433200Block06144_07168 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06144 screenA433200Boundary07168 screenA433200Rows06144_07168 :=
  screenA433200Block06144_06656.append screenA433200Block06656_07168

def screenA433200Rows07168_08192 : List CellEndpoint := screenA433200Rows07168_07680++screenA433200Rows07680_08192
theorem screenA433200Block07168_08192 : GridCertificateBlock screenA433200Parameters screenA433200Boundary07168 screenA433200Boundary08192 screenA433200Rows07168_08192 :=
  screenA433200Block07168_07680.append screenA433200Block07680_08192

def screenA433200Rows06144_08192 : List CellEndpoint := screenA433200Rows06144_07168++screenA433200Rows07168_08192
theorem screenA433200Block06144_08192 : GridCertificateBlock screenA433200Parameters screenA433200Boundary06144 screenA433200Boundary08192 screenA433200Rows06144_08192 :=
  screenA433200Block06144_07168.append screenA433200Block07168_08192

def screenA433200Rows04096_08192 : List CellEndpoint := screenA433200Rows04096_06144++screenA433200Rows06144_08192
theorem screenA433200Block04096_08192 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04096 screenA433200Boundary08192 screenA433200Rows04096_08192 :=
  screenA433200Block04096_06144.append screenA433200Block06144_08192

def screenA433200Rows00000_08192 : List CellEndpoint := screenA433200Rows00000_04096++screenA433200Rows04096_08192
theorem screenA433200Block00000_08192 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00000 screenA433200Boundary08192 screenA433200Rows00000_08192 :=
  screenA433200Block00000_04096.append screenA433200Block04096_08192

def screenA433200Rows08192_09216 : List CellEndpoint := screenA433200Rows08192_08704++screenA433200Rows08704_09216
theorem screenA433200Block08192_09216 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08192 screenA433200Boundary09216 screenA433200Rows08192_09216 :=
  screenA433200Block08192_08704.append screenA433200Block08704_09216

def screenA433200Rows09216_10240 : List CellEndpoint := screenA433200Rows09216_09728++screenA433200Rows09728_10240
theorem screenA433200Block09216_10240 : GridCertificateBlock screenA433200Parameters screenA433200Boundary09216 screenA433200Boundary10240 screenA433200Rows09216_10240 :=
  screenA433200Block09216_09728.append screenA433200Block09728_10240

def screenA433200Rows08192_10240 : List CellEndpoint := screenA433200Rows08192_09216++screenA433200Rows09216_10240
theorem screenA433200Block08192_10240 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08192 screenA433200Boundary10240 screenA433200Rows08192_10240 :=
  screenA433200Block08192_09216.append screenA433200Block09216_10240

def screenA433200Rows10240_11264 : List CellEndpoint := screenA433200Rows10240_10752++screenA433200Rows10752_11264
theorem screenA433200Block10240_11264 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10240 screenA433200Boundary11264 screenA433200Rows10240_11264 :=
  screenA433200Block10240_10752.append screenA433200Block10752_11264

def screenA433200Rows11264_12288 : List CellEndpoint := screenA433200Rows11264_11776++screenA433200Rows11776_12288
theorem screenA433200Block11264_12288 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11264 screenA433200Boundary12288 screenA433200Rows11264_12288 :=
  screenA433200Block11264_11776.append screenA433200Block11776_12288

def screenA433200Rows10240_12288 : List CellEndpoint := screenA433200Rows10240_11264++screenA433200Rows11264_12288
theorem screenA433200Block10240_12288 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10240 screenA433200Boundary12288 screenA433200Rows10240_12288 :=
  screenA433200Block10240_11264.append screenA433200Block11264_12288

def screenA433200Rows08192_12288 : List CellEndpoint := screenA433200Rows08192_10240++screenA433200Rows10240_12288
theorem screenA433200Block08192_12288 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08192 screenA433200Boundary12288 screenA433200Rows08192_12288 :=
  screenA433200Block08192_10240.append screenA433200Block10240_12288

def screenA433200Rows12288_13312 : List CellEndpoint := screenA433200Rows12288_12800++screenA433200Rows12800_13312
theorem screenA433200Block12288_13312 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12288 screenA433200Boundary13312 screenA433200Rows12288_13312 :=
  screenA433200Block12288_12800.append screenA433200Block12800_13312

def screenA433200Rows13312_14336 : List CellEndpoint := screenA433200Rows13312_13824++screenA433200Rows13824_14336
theorem screenA433200Block13312_14336 : GridCertificateBlock screenA433200Parameters screenA433200Boundary13312 screenA433200Boundary14336 screenA433200Rows13312_14336 :=
  screenA433200Block13312_13824.append screenA433200Block13824_14336

def screenA433200Rows12288_14336 : List CellEndpoint := screenA433200Rows12288_13312++screenA433200Rows13312_14336
theorem screenA433200Block12288_14336 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12288 screenA433200Boundary14336 screenA433200Rows12288_14336 :=
  screenA433200Block12288_13312.append screenA433200Block13312_14336

def screenA433200Rows14336_15360 : List CellEndpoint := screenA433200Rows14336_14848++screenA433200Rows14848_15360
theorem screenA433200Block14336_15360 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14336 screenA433200Boundary15360 screenA433200Rows14336_15360 :=
  screenA433200Block14336_14848.append screenA433200Block14848_15360

def screenA433200Rows15360_16384 : List CellEndpoint := screenA433200Rows15360_15872++screenA433200Rows15872_16384
theorem screenA433200Block15360_16384 : GridCertificateBlock screenA433200Parameters screenA433200Boundary15360 screenA433200Boundary16384 screenA433200Rows15360_16384 :=
  screenA433200Block15360_15872.append screenA433200Block15872_16384

def screenA433200Rows14336_16384 : List CellEndpoint := screenA433200Rows14336_15360++screenA433200Rows15360_16384
theorem screenA433200Block14336_16384 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14336 screenA433200Boundary16384 screenA433200Rows14336_16384 :=
  screenA433200Block14336_15360.append screenA433200Block15360_16384

def screenA433200Rows12288_16384 : List CellEndpoint := screenA433200Rows12288_14336++screenA433200Rows14336_16384
theorem screenA433200Block12288_16384 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12288 screenA433200Boundary16384 screenA433200Rows12288_16384 :=
  screenA433200Block12288_14336.append screenA433200Block14336_16384

def screenA433200Rows08192_16384 : List CellEndpoint := screenA433200Rows08192_12288++screenA433200Rows12288_16384
theorem screenA433200Block08192_16384 : GridCertificateBlock screenA433200Parameters screenA433200Boundary08192 screenA433200Boundary16384 screenA433200Rows08192_16384 :=
  screenA433200Block08192_12288.append screenA433200Block12288_16384

def screenA433200Rows00000_16384 : List CellEndpoint := screenA433200Rows00000_08192++screenA433200Rows08192_16384
theorem screenA433200Block00000_16384 : GridCertificateBlock screenA433200Parameters screenA433200Boundary00000 screenA433200Boundary16384 screenA433200Rows00000_16384 :=
  screenA433200Block00000_08192.append screenA433200Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenA433200Length : screenA433200Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenA433200Block00000_16384 rfl rfl
theorem screenA433200Cells : checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 0 screenA433200Rows00000_16384 = true :=
  screenA433200Block00000_16384.quantiles
theorem screenA433200Meta : checkEndpointMeta 3220620870010180000 ⟨8000000,8000000⟩ 0 screenA433200Rows00000_16384 = true :=
  screenA433200Block00000_16384.metadata
theorem screenA433200Moments : screenA433200Parameters.cutBounds.Block 350000 28
    (fastRoundedRows 350000 28 0 screenA433200Rows00000_16384) MomentAccumulator.empty
    screenA433200Boundary00000.lowSuffix screenA433200Boundary16384.highPrefix MomentAccumulator.empty :=
  screenA433200Block00000_16384.moments

end V8.RealModel.ScreenGrid
