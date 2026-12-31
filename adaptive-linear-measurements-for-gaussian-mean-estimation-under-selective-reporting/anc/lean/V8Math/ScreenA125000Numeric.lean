import V8Math.ScreenA125000Data00000
import V8Math.ScreenA125000Data00512
import V8Math.ScreenA125000Data01024
import V8Math.ScreenA125000Data01536
import V8Math.ScreenA125000Data02048
import V8Math.ScreenA125000Data02560
import V8Math.ScreenA125000Data03072
import V8Math.ScreenA125000Data03584
import V8Math.ScreenA125000Data04096
import V8Math.ScreenA125000Data04608
import V8Math.ScreenA125000Data05120
import V8Math.ScreenA125000Data05632
import V8Math.ScreenA125000Data06144
import V8Math.ScreenA125000Data06656
import V8Math.ScreenA125000Data07168
import V8Math.ScreenA125000Data07680
import V8Math.ScreenA125000Data08192
import V8Math.ScreenA125000Data08704
import V8Math.ScreenA125000Data09216
import V8Math.ScreenA125000Data09728
import V8Math.ScreenA125000Data10240
import V8Math.ScreenA125000Data10752
import V8Math.ScreenA125000Data11264
import V8Math.ScreenA125000Data11776
import V8Math.ScreenA125000Data12288
import V8Math.ScreenA125000Data12800
import V8Math.ScreenA125000Data13312
import V8Math.ScreenA125000Data13824
import V8Math.ScreenA125000Data14336
import V8Math.ScreenA125000Data14848
import V8Math.ScreenA125000Data15360
import V8Math.ScreenA125000Data15872

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA125000Rows00000_01024 : List CellEndpoint := screenA125000Rows00000_00512++screenA125000Rows00512_01024
theorem screenA125000Block00000_01024 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00000 screenA125000Boundary01024 screenA125000Rows00000_01024 :=
  screenA125000Block00000_00512.append screenA125000Block00512_01024

def screenA125000Rows01024_02048 : List CellEndpoint := screenA125000Rows01024_01536++screenA125000Rows01536_02048
theorem screenA125000Block01024_02048 : GridCertificateBlock screenA125000Parameters screenA125000Boundary01024 screenA125000Boundary02048 screenA125000Rows01024_02048 :=
  screenA125000Block01024_01536.append screenA125000Block01536_02048

def screenA125000Rows00000_02048 : List CellEndpoint := screenA125000Rows00000_01024++screenA125000Rows01024_02048
theorem screenA125000Block00000_02048 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00000 screenA125000Boundary02048 screenA125000Rows00000_02048 :=
  screenA125000Block00000_01024.append screenA125000Block01024_02048

def screenA125000Rows02048_03072 : List CellEndpoint := screenA125000Rows02048_02560++screenA125000Rows02560_03072
theorem screenA125000Block02048_03072 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02048 screenA125000Boundary03072 screenA125000Rows02048_03072 :=
  screenA125000Block02048_02560.append screenA125000Block02560_03072

def screenA125000Rows03072_04096 : List CellEndpoint := screenA125000Rows03072_03584++screenA125000Rows03584_04096
theorem screenA125000Block03072_04096 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03072 screenA125000Boundary04096 screenA125000Rows03072_04096 :=
  screenA125000Block03072_03584.append screenA125000Block03584_04096

def screenA125000Rows02048_04096 : List CellEndpoint := screenA125000Rows02048_03072++screenA125000Rows03072_04096
theorem screenA125000Block02048_04096 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02048 screenA125000Boundary04096 screenA125000Rows02048_04096 :=
  screenA125000Block02048_03072.append screenA125000Block03072_04096

def screenA125000Rows00000_04096 : List CellEndpoint := screenA125000Rows00000_02048++screenA125000Rows02048_04096
theorem screenA125000Block00000_04096 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00000 screenA125000Boundary04096 screenA125000Rows00000_04096 :=
  screenA125000Block00000_02048.append screenA125000Block02048_04096

def screenA125000Rows04096_05120 : List CellEndpoint := screenA125000Rows04096_04608++screenA125000Rows04608_05120
theorem screenA125000Block04096_05120 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04096 screenA125000Boundary05120 screenA125000Rows04096_05120 :=
  screenA125000Block04096_04608.append screenA125000Block04608_05120

def screenA125000Rows05120_06144 : List CellEndpoint := screenA125000Rows05120_05632++screenA125000Rows05632_06144
theorem screenA125000Block05120_06144 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05120 screenA125000Boundary06144 screenA125000Rows05120_06144 :=
  screenA125000Block05120_05632.append screenA125000Block05632_06144

def screenA125000Rows04096_06144 : List CellEndpoint := screenA125000Rows04096_05120++screenA125000Rows05120_06144
theorem screenA125000Block04096_06144 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04096 screenA125000Boundary06144 screenA125000Rows04096_06144 :=
  screenA125000Block04096_05120.append screenA125000Block05120_06144

def screenA125000Rows06144_07168 : List CellEndpoint := screenA125000Rows06144_06656++screenA125000Rows06656_07168
theorem screenA125000Block06144_07168 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06144 screenA125000Boundary07168 screenA125000Rows06144_07168 :=
  screenA125000Block06144_06656.append screenA125000Block06656_07168

def screenA125000Rows07168_08192 : List CellEndpoint := screenA125000Rows07168_07680++screenA125000Rows07680_08192
theorem screenA125000Block07168_08192 : GridCertificateBlock screenA125000Parameters screenA125000Boundary07168 screenA125000Boundary08192 screenA125000Rows07168_08192 :=
  screenA125000Block07168_07680.append screenA125000Block07680_08192

def screenA125000Rows06144_08192 : List CellEndpoint := screenA125000Rows06144_07168++screenA125000Rows07168_08192
theorem screenA125000Block06144_08192 : GridCertificateBlock screenA125000Parameters screenA125000Boundary06144 screenA125000Boundary08192 screenA125000Rows06144_08192 :=
  screenA125000Block06144_07168.append screenA125000Block07168_08192

def screenA125000Rows04096_08192 : List CellEndpoint := screenA125000Rows04096_06144++screenA125000Rows06144_08192
theorem screenA125000Block04096_08192 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04096 screenA125000Boundary08192 screenA125000Rows04096_08192 :=
  screenA125000Block04096_06144.append screenA125000Block06144_08192

def screenA125000Rows00000_08192 : List CellEndpoint := screenA125000Rows00000_04096++screenA125000Rows04096_08192
theorem screenA125000Block00000_08192 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00000 screenA125000Boundary08192 screenA125000Rows00000_08192 :=
  screenA125000Block00000_04096.append screenA125000Block04096_08192

def screenA125000Rows08192_09216 : List CellEndpoint := screenA125000Rows08192_08704++screenA125000Rows08704_09216
theorem screenA125000Block08192_09216 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08192 screenA125000Boundary09216 screenA125000Rows08192_09216 :=
  screenA125000Block08192_08704.append screenA125000Block08704_09216

def screenA125000Rows09216_10240 : List CellEndpoint := screenA125000Rows09216_09728++screenA125000Rows09728_10240
theorem screenA125000Block09216_10240 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09216 screenA125000Boundary10240 screenA125000Rows09216_10240 :=
  screenA125000Block09216_09728.append screenA125000Block09728_10240

def screenA125000Rows08192_10240 : List CellEndpoint := screenA125000Rows08192_09216++screenA125000Rows09216_10240
theorem screenA125000Block08192_10240 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08192 screenA125000Boundary10240 screenA125000Rows08192_10240 :=
  screenA125000Block08192_09216.append screenA125000Block09216_10240

def screenA125000Rows10240_11264 : List CellEndpoint := screenA125000Rows10240_10752++screenA125000Rows10752_11264
theorem screenA125000Block10240_11264 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10240 screenA125000Boundary11264 screenA125000Rows10240_11264 :=
  screenA125000Block10240_10752.append screenA125000Block10752_11264

def screenA125000Rows11264_12288 : List CellEndpoint := screenA125000Rows11264_11776++screenA125000Rows11776_12288
theorem screenA125000Block11264_12288 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11264 screenA125000Boundary12288 screenA125000Rows11264_12288 :=
  screenA125000Block11264_11776.append screenA125000Block11776_12288

def screenA125000Rows10240_12288 : List CellEndpoint := screenA125000Rows10240_11264++screenA125000Rows11264_12288
theorem screenA125000Block10240_12288 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10240 screenA125000Boundary12288 screenA125000Rows10240_12288 :=
  screenA125000Block10240_11264.append screenA125000Block11264_12288

def screenA125000Rows08192_12288 : List CellEndpoint := screenA125000Rows08192_10240++screenA125000Rows10240_12288
theorem screenA125000Block08192_12288 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08192 screenA125000Boundary12288 screenA125000Rows08192_12288 :=
  screenA125000Block08192_10240.append screenA125000Block10240_12288

def screenA125000Rows12288_13312 : List CellEndpoint := screenA125000Rows12288_12800++screenA125000Rows12800_13312
theorem screenA125000Block12288_13312 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12288 screenA125000Boundary13312 screenA125000Rows12288_13312 :=
  screenA125000Block12288_12800.append screenA125000Block12800_13312

def screenA125000Rows13312_14336 : List CellEndpoint := screenA125000Rows13312_13824++screenA125000Rows13824_14336
theorem screenA125000Block13312_14336 : GridCertificateBlock screenA125000Parameters screenA125000Boundary13312 screenA125000Boundary14336 screenA125000Rows13312_14336 :=
  screenA125000Block13312_13824.append screenA125000Block13824_14336

def screenA125000Rows12288_14336 : List CellEndpoint := screenA125000Rows12288_13312++screenA125000Rows13312_14336
theorem screenA125000Block12288_14336 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12288 screenA125000Boundary14336 screenA125000Rows12288_14336 :=
  screenA125000Block12288_13312.append screenA125000Block13312_14336

def screenA125000Rows14336_15360 : List CellEndpoint := screenA125000Rows14336_14848++screenA125000Rows14848_15360
theorem screenA125000Block14336_15360 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14336 screenA125000Boundary15360 screenA125000Rows14336_15360 :=
  screenA125000Block14336_14848.append screenA125000Block14848_15360

def screenA125000Rows15360_16384 : List CellEndpoint := screenA125000Rows15360_15872++screenA125000Rows15872_16384
theorem screenA125000Block15360_16384 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15360 screenA125000Boundary16384 screenA125000Rows15360_16384 :=
  screenA125000Block15360_15872.append screenA125000Block15872_16384

def screenA125000Rows14336_16384 : List CellEndpoint := screenA125000Rows14336_15360++screenA125000Rows15360_16384
theorem screenA125000Block14336_16384 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14336 screenA125000Boundary16384 screenA125000Rows14336_16384 :=
  screenA125000Block14336_15360.append screenA125000Block15360_16384

def screenA125000Rows12288_16384 : List CellEndpoint := screenA125000Rows12288_14336++screenA125000Rows14336_16384
theorem screenA125000Block12288_16384 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12288 screenA125000Boundary16384 screenA125000Rows12288_16384 :=
  screenA125000Block12288_14336.append screenA125000Block14336_16384

def screenA125000Rows08192_16384 : List CellEndpoint := screenA125000Rows08192_12288++screenA125000Rows12288_16384
theorem screenA125000Block08192_16384 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08192 screenA125000Boundary16384 screenA125000Rows08192_16384 :=
  screenA125000Block08192_12288.append screenA125000Block12288_16384

def screenA125000Rows00000_16384 : List CellEndpoint := screenA125000Rows00000_08192++screenA125000Rows08192_16384
theorem screenA125000Block00000_16384 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00000 screenA125000Boundary16384 screenA125000Rows00000_16384 :=
  screenA125000Block00000_08192.append screenA125000Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenA125000Length : screenA125000Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenA125000Block00000_16384 rfl rfl
theorem screenA125000Cells : checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 0 screenA125000Rows00000_16384 = true :=
  screenA125000Block00000_16384.quantiles
theorem screenA125000Meta : checkEndpointMeta 3593046964375610000 ⟨8000000,8000000⟩ 0 screenA125000Rows00000_16384 = true :=
  screenA125000Block00000_16384.metadata
theorem screenA125000Moments : screenA125000Parameters.cutBounds.Block 94000 23
    (fastRoundedRows 94000 23 0 screenA125000Rows00000_16384) MomentAccumulator.empty
    screenA125000Boundary00000.lowSuffix screenA125000Boundary16384.highPrefix MomentAccumulator.empty :=
  screenA125000Block00000_16384.moments

end V8.RealModel.ScreenGrid
