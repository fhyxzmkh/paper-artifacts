import V8Math.ScreenA156000Data00000
import V8Math.ScreenA156000Data00512
import V8Math.ScreenA156000Data01024
import V8Math.ScreenA156000Data01536
import V8Math.ScreenA156000Data02048
import V8Math.ScreenA156000Data02560
import V8Math.ScreenA156000Data03072
import V8Math.ScreenA156000Data03584
import V8Math.ScreenA156000Data04096
import V8Math.ScreenA156000Data04608
import V8Math.ScreenA156000Data05120
import V8Math.ScreenA156000Data05632
import V8Math.ScreenA156000Data06144
import V8Math.ScreenA156000Data06656
import V8Math.ScreenA156000Data07168
import V8Math.ScreenA156000Data07680
import V8Math.ScreenA156000Data08192
import V8Math.ScreenA156000Data08704
import V8Math.ScreenA156000Data09216
import V8Math.ScreenA156000Data09728
import V8Math.ScreenA156000Data10240
import V8Math.ScreenA156000Data10752
import V8Math.ScreenA156000Data11264
import V8Math.ScreenA156000Data11776
import V8Math.ScreenA156000Data12288
import V8Math.ScreenA156000Data12800
import V8Math.ScreenA156000Data13312
import V8Math.ScreenA156000Data13824
import V8Math.ScreenA156000Data14336
import V8Math.ScreenA156000Data14848
import V8Math.ScreenA156000Data15360
import V8Math.ScreenA156000Data15872

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA156000Rows00000_01024 : List CellEndpoint := screenA156000Rows00000_00512++screenA156000Rows00512_01024
theorem screenA156000Block00000_01024 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00000 screenA156000Boundary01024 screenA156000Rows00000_01024 :=
  screenA156000Block00000_00512.append screenA156000Block00512_01024

def screenA156000Rows01024_02048 : List CellEndpoint := screenA156000Rows01024_01536++screenA156000Rows01536_02048
theorem screenA156000Block01024_02048 : GridCertificateBlock screenA156000Parameters screenA156000Boundary01024 screenA156000Boundary02048 screenA156000Rows01024_02048 :=
  screenA156000Block01024_01536.append screenA156000Block01536_02048

def screenA156000Rows00000_02048 : List CellEndpoint := screenA156000Rows00000_01024++screenA156000Rows01024_02048
theorem screenA156000Block00000_02048 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00000 screenA156000Boundary02048 screenA156000Rows00000_02048 :=
  screenA156000Block00000_01024.append screenA156000Block01024_02048

def screenA156000Rows02048_03072 : List CellEndpoint := screenA156000Rows02048_02560++screenA156000Rows02560_03072
theorem screenA156000Block02048_03072 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02048 screenA156000Boundary03072 screenA156000Rows02048_03072 :=
  screenA156000Block02048_02560.append screenA156000Block02560_03072

def screenA156000Rows03072_04096 : List CellEndpoint := screenA156000Rows03072_03584++screenA156000Rows03584_04096
theorem screenA156000Block03072_04096 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03072 screenA156000Boundary04096 screenA156000Rows03072_04096 :=
  screenA156000Block03072_03584.append screenA156000Block03584_04096

def screenA156000Rows02048_04096 : List CellEndpoint := screenA156000Rows02048_03072++screenA156000Rows03072_04096
theorem screenA156000Block02048_04096 : GridCertificateBlock screenA156000Parameters screenA156000Boundary02048 screenA156000Boundary04096 screenA156000Rows02048_04096 :=
  screenA156000Block02048_03072.append screenA156000Block03072_04096

def screenA156000Rows00000_04096 : List CellEndpoint := screenA156000Rows00000_02048++screenA156000Rows02048_04096
theorem screenA156000Block00000_04096 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00000 screenA156000Boundary04096 screenA156000Rows00000_04096 :=
  screenA156000Block00000_02048.append screenA156000Block02048_04096

def screenA156000Rows04096_05120 : List CellEndpoint := screenA156000Rows04096_04608++screenA156000Rows04608_05120
theorem screenA156000Block04096_05120 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04096 screenA156000Boundary05120 screenA156000Rows04096_05120 :=
  screenA156000Block04096_04608.append screenA156000Block04608_05120

def screenA156000Rows05120_06144 : List CellEndpoint := screenA156000Rows05120_05632++screenA156000Rows05632_06144
theorem screenA156000Block05120_06144 : GridCertificateBlock screenA156000Parameters screenA156000Boundary05120 screenA156000Boundary06144 screenA156000Rows05120_06144 :=
  screenA156000Block05120_05632.append screenA156000Block05632_06144

def screenA156000Rows04096_06144 : List CellEndpoint := screenA156000Rows04096_05120++screenA156000Rows05120_06144
theorem screenA156000Block04096_06144 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04096 screenA156000Boundary06144 screenA156000Rows04096_06144 :=
  screenA156000Block04096_05120.append screenA156000Block05120_06144

def screenA156000Rows06144_07168 : List CellEndpoint := screenA156000Rows06144_06656++screenA156000Rows06656_07168
theorem screenA156000Block06144_07168 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06144 screenA156000Boundary07168 screenA156000Rows06144_07168 :=
  screenA156000Block06144_06656.append screenA156000Block06656_07168

def screenA156000Rows07168_08192 : List CellEndpoint := screenA156000Rows07168_07680++screenA156000Rows07680_08192
theorem screenA156000Block07168_08192 : GridCertificateBlock screenA156000Parameters screenA156000Boundary07168 screenA156000Boundary08192 screenA156000Rows07168_08192 :=
  screenA156000Block07168_07680.append screenA156000Block07680_08192

def screenA156000Rows06144_08192 : List CellEndpoint := screenA156000Rows06144_07168++screenA156000Rows07168_08192
theorem screenA156000Block06144_08192 : GridCertificateBlock screenA156000Parameters screenA156000Boundary06144 screenA156000Boundary08192 screenA156000Rows06144_08192 :=
  screenA156000Block06144_07168.append screenA156000Block07168_08192

def screenA156000Rows04096_08192 : List CellEndpoint := screenA156000Rows04096_06144++screenA156000Rows06144_08192
theorem screenA156000Block04096_08192 : GridCertificateBlock screenA156000Parameters screenA156000Boundary04096 screenA156000Boundary08192 screenA156000Rows04096_08192 :=
  screenA156000Block04096_06144.append screenA156000Block06144_08192

def screenA156000Rows00000_08192 : List CellEndpoint := screenA156000Rows00000_04096++screenA156000Rows04096_08192
theorem screenA156000Block00000_08192 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00000 screenA156000Boundary08192 screenA156000Rows00000_08192 :=
  screenA156000Block00000_04096.append screenA156000Block04096_08192

def screenA156000Rows08192_09216 : List CellEndpoint := screenA156000Rows08192_08704++screenA156000Rows08704_09216
theorem screenA156000Block08192_09216 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08192 screenA156000Boundary09216 screenA156000Rows08192_09216 :=
  screenA156000Block08192_08704.append screenA156000Block08704_09216

def screenA156000Rows09216_10240 : List CellEndpoint := screenA156000Rows09216_09728++screenA156000Rows09728_10240
theorem screenA156000Block09216_10240 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09216 screenA156000Boundary10240 screenA156000Rows09216_10240 :=
  screenA156000Block09216_09728.append screenA156000Block09728_10240

def screenA156000Rows08192_10240 : List CellEndpoint := screenA156000Rows08192_09216++screenA156000Rows09216_10240
theorem screenA156000Block08192_10240 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08192 screenA156000Boundary10240 screenA156000Rows08192_10240 :=
  screenA156000Block08192_09216.append screenA156000Block09216_10240

def screenA156000Rows10240_11264 : List CellEndpoint := screenA156000Rows10240_10752++screenA156000Rows10752_11264
theorem screenA156000Block10240_11264 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10240 screenA156000Boundary11264 screenA156000Rows10240_11264 :=
  screenA156000Block10240_10752.append screenA156000Block10752_11264

def screenA156000Rows11264_12288 : List CellEndpoint := screenA156000Rows11264_11776++screenA156000Rows11776_12288
theorem screenA156000Block11264_12288 : GridCertificateBlock screenA156000Parameters screenA156000Boundary11264 screenA156000Boundary12288 screenA156000Rows11264_12288 :=
  screenA156000Block11264_11776.append screenA156000Block11776_12288

def screenA156000Rows10240_12288 : List CellEndpoint := screenA156000Rows10240_11264++screenA156000Rows11264_12288
theorem screenA156000Block10240_12288 : GridCertificateBlock screenA156000Parameters screenA156000Boundary10240 screenA156000Boundary12288 screenA156000Rows10240_12288 :=
  screenA156000Block10240_11264.append screenA156000Block11264_12288

def screenA156000Rows08192_12288 : List CellEndpoint := screenA156000Rows08192_10240++screenA156000Rows10240_12288
theorem screenA156000Block08192_12288 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08192 screenA156000Boundary12288 screenA156000Rows08192_12288 :=
  screenA156000Block08192_10240.append screenA156000Block10240_12288

def screenA156000Rows12288_13312 : List CellEndpoint := screenA156000Rows12288_12800++screenA156000Rows12800_13312
theorem screenA156000Block12288_13312 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12288 screenA156000Boundary13312 screenA156000Rows12288_13312 :=
  screenA156000Block12288_12800.append screenA156000Block12800_13312

def screenA156000Rows13312_14336 : List CellEndpoint := screenA156000Rows13312_13824++screenA156000Rows13824_14336
theorem screenA156000Block13312_14336 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13312 screenA156000Boundary14336 screenA156000Rows13312_14336 :=
  screenA156000Block13312_13824.append screenA156000Block13824_14336

def screenA156000Rows12288_14336 : List CellEndpoint := screenA156000Rows12288_13312++screenA156000Rows13312_14336
theorem screenA156000Block12288_14336 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12288 screenA156000Boundary14336 screenA156000Rows12288_14336 :=
  screenA156000Block12288_13312.append screenA156000Block13312_14336

def screenA156000Rows14336_15360 : List CellEndpoint := screenA156000Rows14336_14848++screenA156000Rows14848_15360
theorem screenA156000Block14336_15360 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14336 screenA156000Boundary15360 screenA156000Rows14336_15360 :=
  screenA156000Block14336_14848.append screenA156000Block14848_15360

def screenA156000Rows15360_16384 : List CellEndpoint := screenA156000Rows15360_15872++screenA156000Rows15872_16384
theorem screenA156000Block15360_16384 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15360 screenA156000Boundary16384 screenA156000Rows15360_16384 :=
  screenA156000Block15360_15872.append screenA156000Block15872_16384

def screenA156000Rows14336_16384 : List CellEndpoint := screenA156000Rows14336_15360++screenA156000Rows15360_16384
theorem screenA156000Block14336_16384 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14336 screenA156000Boundary16384 screenA156000Rows14336_16384 :=
  screenA156000Block14336_15360.append screenA156000Block15360_16384

def screenA156000Rows12288_16384 : List CellEndpoint := screenA156000Rows12288_14336++screenA156000Rows14336_16384
theorem screenA156000Block12288_16384 : GridCertificateBlock screenA156000Parameters screenA156000Boundary12288 screenA156000Boundary16384 screenA156000Rows12288_16384 :=
  screenA156000Block12288_14336.append screenA156000Block14336_16384

def screenA156000Rows08192_16384 : List CellEndpoint := screenA156000Rows08192_12288++screenA156000Rows12288_16384
theorem screenA156000Block08192_16384 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08192 screenA156000Boundary16384 screenA156000Rows08192_16384 :=
  screenA156000Block08192_12288.append screenA156000Block12288_16384

def screenA156000Rows00000_16384 : List CellEndpoint := screenA156000Rows00000_08192++screenA156000Rows08192_16384
theorem screenA156000Block00000_16384 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00000 screenA156000Boundary16384 screenA156000Rows00000_16384 :=
  screenA156000Block00000_08192.append screenA156000Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenA156000Length : screenA156000Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenA156000Block00000_16384 rfl rfl
theorem screenA156000Cells : checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 0 screenA156000Rows00000_16384 = true :=
  screenA156000Block00000_16384.quantiles
theorem screenA156000Meta : checkEndpointMeta 3513637866041170000 ⟨8000000,8000000⟩ 0 screenA156000Rows00000_16384 = true :=
  screenA156000Block00000_16384.metadata
theorem screenA156000Moments : screenA156000Parameters.cutBounds.Block 119000 24
    (fastRoundedRows 119000 24 0 screenA156000Rows00000_16384) MomentAccumulator.empty
    screenA156000Boundary00000.lowSuffix screenA156000Boundary16384.highPrefix MomentAccumulator.empty :=
  screenA156000Block00000_16384.moments

end V8.RealModel.ScreenGrid
