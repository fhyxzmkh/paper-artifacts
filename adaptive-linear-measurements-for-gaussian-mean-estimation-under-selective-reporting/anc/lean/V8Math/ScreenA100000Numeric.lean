import V8Math.ScreenA100000Data00000
import V8Math.ScreenA100000Data00256
import V8Math.ScreenA100000Data00512
import V8Math.ScreenA100000Data00768
import V8Math.ScreenA100000Data01024
import V8Math.ScreenA100000Data01280
import V8Math.ScreenA100000Data01536
import V8Math.ScreenA100000Data01792
import V8Math.ScreenA100000Data02048
import V8Math.ScreenA100000Data02304
import V8Math.ScreenA100000Data02560
import V8Math.ScreenA100000Data02816
import V8Math.ScreenA100000Data03072
import V8Math.ScreenA100000Data03328
import V8Math.ScreenA100000Data03584
import V8Math.ScreenA100000Data03840
import V8Math.ScreenA100000Data04096
import V8Math.ScreenA100000Data04352
import V8Math.ScreenA100000Data04608
import V8Math.ScreenA100000Data04864
import V8Math.ScreenA100000Data05120
import V8Math.ScreenA100000Data05376
import V8Math.ScreenA100000Data05632
import V8Math.ScreenA100000Data05888
import V8Math.ScreenA100000Data06144
import V8Math.ScreenA100000Data06400
import V8Math.ScreenA100000Data06656
import V8Math.ScreenA100000Data06912
import V8Math.ScreenA100000Data07168
import V8Math.ScreenA100000Data07424
import V8Math.ScreenA100000Data07680
import V8Math.ScreenA100000Data07936
import V8Math.ScreenA100000Data08192
import V8Math.ScreenA100000Data08448
import V8Math.ScreenA100000Data08704
import V8Math.ScreenA100000Data08960
import V8Math.ScreenA100000Data09216
import V8Math.ScreenA100000Data09472
import V8Math.ScreenA100000Data09728
import V8Math.ScreenA100000Data09984
import V8Math.ScreenA100000Data10240
import V8Math.ScreenA100000Data10496
import V8Math.ScreenA100000Data10752
import V8Math.ScreenA100000Data11008
import V8Math.ScreenA100000Data11264
import V8Math.ScreenA100000Data11520
import V8Math.ScreenA100000Data11776
import V8Math.ScreenA100000Data12032
import V8Math.ScreenA100000Data12288
import V8Math.ScreenA100000Data12544
import V8Math.ScreenA100000Data12800
import V8Math.ScreenA100000Data13056
import V8Math.ScreenA100000Data13312
import V8Math.ScreenA100000Data13568
import V8Math.ScreenA100000Data13824
import V8Math.ScreenA100000Data14080
import V8Math.ScreenA100000Data14336
import V8Math.ScreenA100000Data14592
import V8Math.ScreenA100000Data14848
import V8Math.ScreenA100000Data15104
import V8Math.ScreenA100000Data15360
import V8Math.ScreenA100000Data15616
import V8Math.ScreenA100000Data15872
import V8Math.ScreenA100000Data16128

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA100000Rows00000_00512 : List CellEndpoint := screenA100000Rows00000_00256++screenA100000Rows00256_00512
theorem screenA100000Block00000_00512 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00000 screenA100000Boundary00512 screenA100000Rows00000_00512 :=
  screenA100000Block00000_00256.append screenA100000Block00256_00512

def screenA100000Rows00512_01024 : List CellEndpoint := screenA100000Rows00512_00768++screenA100000Rows00768_01024
theorem screenA100000Block00512_01024 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00512 screenA100000Boundary01024 screenA100000Rows00512_01024 :=
  screenA100000Block00512_00768.append screenA100000Block00768_01024

def screenA100000Rows00000_01024 : List CellEndpoint := screenA100000Rows00000_00512++screenA100000Rows00512_01024
theorem screenA100000Block00000_01024 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00000 screenA100000Boundary01024 screenA100000Rows00000_01024 :=
  screenA100000Block00000_00512.append screenA100000Block00512_01024

def screenA100000Rows01024_01536 : List CellEndpoint := screenA100000Rows01024_01280++screenA100000Rows01280_01536
theorem screenA100000Block01024_01536 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01024 screenA100000Boundary01536 screenA100000Rows01024_01536 :=
  screenA100000Block01024_01280.append screenA100000Block01280_01536

def screenA100000Rows01536_02048 : List CellEndpoint := screenA100000Rows01536_01792++screenA100000Rows01792_02048
theorem screenA100000Block01536_02048 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01536 screenA100000Boundary02048 screenA100000Rows01536_02048 :=
  screenA100000Block01536_01792.append screenA100000Block01792_02048

def screenA100000Rows01024_02048 : List CellEndpoint := screenA100000Rows01024_01536++screenA100000Rows01536_02048
theorem screenA100000Block01024_02048 : GridCertificateBlock screenA100000Parameters screenA100000Boundary01024 screenA100000Boundary02048 screenA100000Rows01024_02048 :=
  screenA100000Block01024_01536.append screenA100000Block01536_02048

def screenA100000Rows00000_02048 : List CellEndpoint := screenA100000Rows00000_01024++screenA100000Rows01024_02048
theorem screenA100000Block00000_02048 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00000 screenA100000Boundary02048 screenA100000Rows00000_02048 :=
  screenA100000Block00000_01024.append screenA100000Block01024_02048

def screenA100000Rows02048_02560 : List CellEndpoint := screenA100000Rows02048_02304++screenA100000Rows02304_02560
theorem screenA100000Block02048_02560 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02048 screenA100000Boundary02560 screenA100000Rows02048_02560 :=
  screenA100000Block02048_02304.append screenA100000Block02304_02560

def screenA100000Rows02560_03072 : List CellEndpoint := screenA100000Rows02560_02816++screenA100000Rows02816_03072
theorem screenA100000Block02560_03072 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02560 screenA100000Boundary03072 screenA100000Rows02560_03072 :=
  screenA100000Block02560_02816.append screenA100000Block02816_03072

def screenA100000Rows02048_03072 : List CellEndpoint := screenA100000Rows02048_02560++screenA100000Rows02560_03072
theorem screenA100000Block02048_03072 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02048 screenA100000Boundary03072 screenA100000Rows02048_03072 :=
  screenA100000Block02048_02560.append screenA100000Block02560_03072

def screenA100000Rows03072_03584 : List CellEndpoint := screenA100000Rows03072_03328++screenA100000Rows03328_03584
theorem screenA100000Block03072_03584 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03072 screenA100000Boundary03584 screenA100000Rows03072_03584 :=
  screenA100000Block03072_03328.append screenA100000Block03328_03584

def screenA100000Rows03584_04096 : List CellEndpoint := screenA100000Rows03584_03840++screenA100000Rows03840_04096
theorem screenA100000Block03584_04096 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03584 screenA100000Boundary04096 screenA100000Rows03584_04096 :=
  screenA100000Block03584_03840.append screenA100000Block03840_04096

def screenA100000Rows03072_04096 : List CellEndpoint := screenA100000Rows03072_03584++screenA100000Rows03584_04096
theorem screenA100000Block03072_04096 : GridCertificateBlock screenA100000Parameters screenA100000Boundary03072 screenA100000Boundary04096 screenA100000Rows03072_04096 :=
  screenA100000Block03072_03584.append screenA100000Block03584_04096

def screenA100000Rows02048_04096 : List CellEndpoint := screenA100000Rows02048_03072++screenA100000Rows03072_04096
theorem screenA100000Block02048_04096 : GridCertificateBlock screenA100000Parameters screenA100000Boundary02048 screenA100000Boundary04096 screenA100000Rows02048_04096 :=
  screenA100000Block02048_03072.append screenA100000Block03072_04096

def screenA100000Rows00000_04096 : List CellEndpoint := screenA100000Rows00000_02048++screenA100000Rows02048_04096
theorem screenA100000Block00000_04096 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00000 screenA100000Boundary04096 screenA100000Rows00000_04096 :=
  screenA100000Block00000_02048.append screenA100000Block02048_04096

def screenA100000Rows04096_04608 : List CellEndpoint := screenA100000Rows04096_04352++screenA100000Rows04352_04608
theorem screenA100000Block04096_04608 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04096 screenA100000Boundary04608 screenA100000Rows04096_04608 :=
  screenA100000Block04096_04352.append screenA100000Block04352_04608

def screenA100000Rows04608_05120 : List CellEndpoint := screenA100000Rows04608_04864++screenA100000Rows04864_05120
theorem screenA100000Block04608_05120 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04608 screenA100000Boundary05120 screenA100000Rows04608_05120 :=
  screenA100000Block04608_04864.append screenA100000Block04864_05120

def screenA100000Rows04096_05120 : List CellEndpoint := screenA100000Rows04096_04608++screenA100000Rows04608_05120
theorem screenA100000Block04096_05120 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04096 screenA100000Boundary05120 screenA100000Rows04096_05120 :=
  screenA100000Block04096_04608.append screenA100000Block04608_05120

def screenA100000Rows05120_05632 : List CellEndpoint := screenA100000Rows05120_05376++screenA100000Rows05376_05632
theorem screenA100000Block05120_05632 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05120 screenA100000Boundary05632 screenA100000Rows05120_05632 :=
  screenA100000Block05120_05376.append screenA100000Block05376_05632

def screenA100000Rows05632_06144 : List CellEndpoint := screenA100000Rows05632_05888++screenA100000Rows05888_06144
theorem screenA100000Block05632_06144 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05632 screenA100000Boundary06144 screenA100000Rows05632_06144 :=
  screenA100000Block05632_05888.append screenA100000Block05888_06144

def screenA100000Rows05120_06144 : List CellEndpoint := screenA100000Rows05120_05632++screenA100000Rows05632_06144
theorem screenA100000Block05120_06144 : GridCertificateBlock screenA100000Parameters screenA100000Boundary05120 screenA100000Boundary06144 screenA100000Rows05120_06144 :=
  screenA100000Block05120_05632.append screenA100000Block05632_06144

def screenA100000Rows04096_06144 : List CellEndpoint := screenA100000Rows04096_05120++screenA100000Rows05120_06144
theorem screenA100000Block04096_06144 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04096 screenA100000Boundary06144 screenA100000Rows04096_06144 :=
  screenA100000Block04096_05120.append screenA100000Block05120_06144

def screenA100000Rows06144_06656 : List CellEndpoint := screenA100000Rows06144_06400++screenA100000Rows06400_06656
theorem screenA100000Block06144_06656 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06144 screenA100000Boundary06656 screenA100000Rows06144_06656 :=
  screenA100000Block06144_06400.append screenA100000Block06400_06656

def screenA100000Rows06656_07168 : List CellEndpoint := screenA100000Rows06656_06912++screenA100000Rows06912_07168
theorem screenA100000Block06656_07168 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06656 screenA100000Boundary07168 screenA100000Rows06656_07168 :=
  screenA100000Block06656_06912.append screenA100000Block06912_07168

def screenA100000Rows06144_07168 : List CellEndpoint := screenA100000Rows06144_06656++screenA100000Rows06656_07168
theorem screenA100000Block06144_07168 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06144 screenA100000Boundary07168 screenA100000Rows06144_07168 :=
  screenA100000Block06144_06656.append screenA100000Block06656_07168

def screenA100000Rows07168_07680 : List CellEndpoint := screenA100000Rows07168_07424++screenA100000Rows07424_07680
theorem screenA100000Block07168_07680 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07168 screenA100000Boundary07680 screenA100000Rows07168_07680 :=
  screenA100000Block07168_07424.append screenA100000Block07424_07680

def screenA100000Rows07680_08192 : List CellEndpoint := screenA100000Rows07680_07936++screenA100000Rows07936_08192
theorem screenA100000Block07680_08192 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07680 screenA100000Boundary08192 screenA100000Rows07680_08192 :=
  screenA100000Block07680_07936.append screenA100000Block07936_08192

def screenA100000Rows07168_08192 : List CellEndpoint := screenA100000Rows07168_07680++screenA100000Rows07680_08192
theorem screenA100000Block07168_08192 : GridCertificateBlock screenA100000Parameters screenA100000Boundary07168 screenA100000Boundary08192 screenA100000Rows07168_08192 :=
  screenA100000Block07168_07680.append screenA100000Block07680_08192

def screenA100000Rows06144_08192 : List CellEndpoint := screenA100000Rows06144_07168++screenA100000Rows07168_08192
theorem screenA100000Block06144_08192 : GridCertificateBlock screenA100000Parameters screenA100000Boundary06144 screenA100000Boundary08192 screenA100000Rows06144_08192 :=
  screenA100000Block06144_07168.append screenA100000Block07168_08192

def screenA100000Rows04096_08192 : List CellEndpoint := screenA100000Rows04096_06144++screenA100000Rows06144_08192
theorem screenA100000Block04096_08192 : GridCertificateBlock screenA100000Parameters screenA100000Boundary04096 screenA100000Boundary08192 screenA100000Rows04096_08192 :=
  screenA100000Block04096_06144.append screenA100000Block06144_08192

def screenA100000Rows00000_08192 : List CellEndpoint := screenA100000Rows00000_04096++screenA100000Rows04096_08192
theorem screenA100000Block00000_08192 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00000 screenA100000Boundary08192 screenA100000Rows00000_08192 :=
  screenA100000Block00000_04096.append screenA100000Block04096_08192

def screenA100000Rows08192_08704 : List CellEndpoint := screenA100000Rows08192_08448++screenA100000Rows08448_08704
theorem screenA100000Block08192_08704 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08192 screenA100000Boundary08704 screenA100000Rows08192_08704 :=
  screenA100000Block08192_08448.append screenA100000Block08448_08704

def screenA100000Rows08704_09216 : List CellEndpoint := screenA100000Rows08704_08960++screenA100000Rows08960_09216
theorem screenA100000Block08704_09216 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08704 screenA100000Boundary09216 screenA100000Rows08704_09216 :=
  screenA100000Block08704_08960.append screenA100000Block08960_09216

def screenA100000Rows08192_09216 : List CellEndpoint := screenA100000Rows08192_08704++screenA100000Rows08704_09216
theorem screenA100000Block08192_09216 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08192 screenA100000Boundary09216 screenA100000Rows08192_09216 :=
  screenA100000Block08192_08704.append screenA100000Block08704_09216

def screenA100000Rows09216_09728 : List CellEndpoint := screenA100000Rows09216_09472++screenA100000Rows09472_09728
theorem screenA100000Block09216_09728 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09216 screenA100000Boundary09728 screenA100000Rows09216_09728 :=
  screenA100000Block09216_09472.append screenA100000Block09472_09728

def screenA100000Rows09728_10240 : List CellEndpoint := screenA100000Rows09728_09984++screenA100000Rows09984_10240
theorem screenA100000Block09728_10240 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09728 screenA100000Boundary10240 screenA100000Rows09728_10240 :=
  screenA100000Block09728_09984.append screenA100000Block09984_10240

def screenA100000Rows09216_10240 : List CellEndpoint := screenA100000Rows09216_09728++screenA100000Rows09728_10240
theorem screenA100000Block09216_10240 : GridCertificateBlock screenA100000Parameters screenA100000Boundary09216 screenA100000Boundary10240 screenA100000Rows09216_10240 :=
  screenA100000Block09216_09728.append screenA100000Block09728_10240

def screenA100000Rows08192_10240 : List CellEndpoint := screenA100000Rows08192_09216++screenA100000Rows09216_10240
theorem screenA100000Block08192_10240 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08192 screenA100000Boundary10240 screenA100000Rows08192_10240 :=
  screenA100000Block08192_09216.append screenA100000Block09216_10240

def screenA100000Rows10240_10752 : List CellEndpoint := screenA100000Rows10240_10496++screenA100000Rows10496_10752
theorem screenA100000Block10240_10752 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10240 screenA100000Boundary10752 screenA100000Rows10240_10752 :=
  screenA100000Block10240_10496.append screenA100000Block10496_10752

def screenA100000Rows10752_11264 : List CellEndpoint := screenA100000Rows10752_11008++screenA100000Rows11008_11264
theorem screenA100000Block10752_11264 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10752 screenA100000Boundary11264 screenA100000Rows10752_11264 :=
  screenA100000Block10752_11008.append screenA100000Block11008_11264

def screenA100000Rows10240_11264 : List CellEndpoint := screenA100000Rows10240_10752++screenA100000Rows10752_11264
theorem screenA100000Block10240_11264 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10240 screenA100000Boundary11264 screenA100000Rows10240_11264 :=
  screenA100000Block10240_10752.append screenA100000Block10752_11264

def screenA100000Rows11264_11776 : List CellEndpoint := screenA100000Rows11264_11520++screenA100000Rows11520_11776
theorem screenA100000Block11264_11776 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11264 screenA100000Boundary11776 screenA100000Rows11264_11776 :=
  screenA100000Block11264_11520.append screenA100000Block11520_11776

def screenA100000Rows11776_12288 : List CellEndpoint := screenA100000Rows11776_12032++screenA100000Rows12032_12288
theorem screenA100000Block11776_12288 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11776 screenA100000Boundary12288 screenA100000Rows11776_12288 :=
  screenA100000Block11776_12032.append screenA100000Block12032_12288

def screenA100000Rows11264_12288 : List CellEndpoint := screenA100000Rows11264_11776++screenA100000Rows11776_12288
theorem screenA100000Block11264_12288 : GridCertificateBlock screenA100000Parameters screenA100000Boundary11264 screenA100000Boundary12288 screenA100000Rows11264_12288 :=
  screenA100000Block11264_11776.append screenA100000Block11776_12288

def screenA100000Rows10240_12288 : List CellEndpoint := screenA100000Rows10240_11264++screenA100000Rows11264_12288
theorem screenA100000Block10240_12288 : GridCertificateBlock screenA100000Parameters screenA100000Boundary10240 screenA100000Boundary12288 screenA100000Rows10240_12288 :=
  screenA100000Block10240_11264.append screenA100000Block11264_12288

def screenA100000Rows08192_12288 : List CellEndpoint := screenA100000Rows08192_10240++screenA100000Rows10240_12288
theorem screenA100000Block08192_12288 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08192 screenA100000Boundary12288 screenA100000Rows08192_12288 :=
  screenA100000Block08192_10240.append screenA100000Block10240_12288

def screenA100000Rows12288_12800 : List CellEndpoint := screenA100000Rows12288_12544++screenA100000Rows12544_12800
theorem screenA100000Block12288_12800 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12288 screenA100000Boundary12800 screenA100000Rows12288_12800 :=
  screenA100000Block12288_12544.append screenA100000Block12544_12800

def screenA100000Rows12800_13312 : List CellEndpoint := screenA100000Rows12800_13056++screenA100000Rows13056_13312
theorem screenA100000Block12800_13312 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12800 screenA100000Boundary13312 screenA100000Rows12800_13312 :=
  screenA100000Block12800_13056.append screenA100000Block13056_13312

def screenA100000Rows12288_13312 : List CellEndpoint := screenA100000Rows12288_12800++screenA100000Rows12800_13312
theorem screenA100000Block12288_13312 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12288 screenA100000Boundary13312 screenA100000Rows12288_13312 :=
  screenA100000Block12288_12800.append screenA100000Block12800_13312

def screenA100000Rows13312_13824 : List CellEndpoint := screenA100000Rows13312_13568++screenA100000Rows13568_13824
theorem screenA100000Block13312_13824 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13312 screenA100000Boundary13824 screenA100000Rows13312_13824 :=
  screenA100000Block13312_13568.append screenA100000Block13568_13824

def screenA100000Rows13824_14336 : List CellEndpoint := screenA100000Rows13824_14080++screenA100000Rows14080_14336
theorem screenA100000Block13824_14336 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13824 screenA100000Boundary14336 screenA100000Rows13824_14336 :=
  screenA100000Block13824_14080.append screenA100000Block14080_14336

def screenA100000Rows13312_14336 : List CellEndpoint := screenA100000Rows13312_13824++screenA100000Rows13824_14336
theorem screenA100000Block13312_14336 : GridCertificateBlock screenA100000Parameters screenA100000Boundary13312 screenA100000Boundary14336 screenA100000Rows13312_14336 :=
  screenA100000Block13312_13824.append screenA100000Block13824_14336

def screenA100000Rows12288_14336 : List CellEndpoint := screenA100000Rows12288_13312++screenA100000Rows13312_14336
theorem screenA100000Block12288_14336 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12288 screenA100000Boundary14336 screenA100000Rows12288_14336 :=
  screenA100000Block12288_13312.append screenA100000Block13312_14336

def screenA100000Rows14336_14848 : List CellEndpoint := screenA100000Rows14336_14592++screenA100000Rows14592_14848
theorem screenA100000Block14336_14848 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14336 screenA100000Boundary14848 screenA100000Rows14336_14848 :=
  screenA100000Block14336_14592.append screenA100000Block14592_14848

def screenA100000Rows14848_15360 : List CellEndpoint := screenA100000Rows14848_15104++screenA100000Rows15104_15360
theorem screenA100000Block14848_15360 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14848 screenA100000Boundary15360 screenA100000Rows14848_15360 :=
  screenA100000Block14848_15104.append screenA100000Block15104_15360

def screenA100000Rows14336_15360 : List CellEndpoint := screenA100000Rows14336_14848++screenA100000Rows14848_15360
theorem screenA100000Block14336_15360 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14336 screenA100000Boundary15360 screenA100000Rows14336_15360 :=
  screenA100000Block14336_14848.append screenA100000Block14848_15360

def screenA100000Rows15360_15872 : List CellEndpoint := screenA100000Rows15360_15616++screenA100000Rows15616_15872
theorem screenA100000Block15360_15872 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15360 screenA100000Boundary15872 screenA100000Rows15360_15872 :=
  screenA100000Block15360_15616.append screenA100000Block15616_15872

def screenA100000Rows15872_16384 : List CellEndpoint := screenA100000Rows15872_16128++screenA100000Rows16128_16384
theorem screenA100000Block15872_16384 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15872 screenA100000Boundary16384 screenA100000Rows15872_16384 :=
  screenA100000Block15872_16128.append screenA100000Block16128_16384

def screenA100000Rows15360_16384 : List CellEndpoint := screenA100000Rows15360_15872++screenA100000Rows15872_16384
theorem screenA100000Block15360_16384 : GridCertificateBlock screenA100000Parameters screenA100000Boundary15360 screenA100000Boundary16384 screenA100000Rows15360_16384 :=
  screenA100000Block15360_15872.append screenA100000Block15872_16384

def screenA100000Rows14336_16384 : List CellEndpoint := screenA100000Rows14336_15360++screenA100000Rows15360_16384
theorem screenA100000Block14336_16384 : GridCertificateBlock screenA100000Parameters screenA100000Boundary14336 screenA100000Boundary16384 screenA100000Rows14336_16384 :=
  screenA100000Block14336_15360.append screenA100000Block15360_16384

def screenA100000Rows12288_16384 : List CellEndpoint := screenA100000Rows12288_14336++screenA100000Rows14336_16384
theorem screenA100000Block12288_16384 : GridCertificateBlock screenA100000Parameters screenA100000Boundary12288 screenA100000Boundary16384 screenA100000Rows12288_16384 :=
  screenA100000Block12288_14336.append screenA100000Block14336_16384

def screenA100000Rows08192_16384 : List CellEndpoint := screenA100000Rows08192_12288++screenA100000Rows12288_16384
theorem screenA100000Block08192_16384 : GridCertificateBlock screenA100000Parameters screenA100000Boundary08192 screenA100000Boundary16384 screenA100000Rows08192_16384 :=
  screenA100000Block08192_12288.append screenA100000Block12288_16384

def screenA100000Rows00000_16384 : List CellEndpoint := screenA100000Rows00000_08192++screenA100000Rows08192_16384
theorem screenA100000Block00000_16384 : GridCertificateBlock screenA100000Parameters screenA100000Boundary00000 screenA100000Boundary16384 screenA100000Rows00000_16384 :=
  screenA100000Block00000_08192.append screenA100000Block08192_16384

private theorem length_of_grid_block {cfg : ScreenGridParameters} {a b : GridBoundary}
    {rows : List CellEndpoint} (hBlock : GridCertificateBlock cfg a b rows)
    (ha : a.position = 0) (hb : b.position = rowsPerGrid) :
    rows.length = rowsPerGrid := by
  have h := hBlock.length_eq
  rwa [ha,Nat.zero_add,hb] at h

theorem screenA100000Length : screenA100000Rows00000_16384.length = rowsPerGrid :=
  length_of_grid_block screenA100000Block00000_16384 rfl rfl
theorem screenA100000Cells : checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 0 screenA100000Rows00000_16384 = true :=
  screenA100000Block00000_16384.quantiles
theorem screenA100000Meta : checkEndpointMeta 3680605265743560000 ⟨8000000,8000000⟩ 0 screenA100000Rows00000_16384 = true :=
  screenA100000Block00000_16384.metadata
theorem screenA100000Moments : screenA100000Parameters.cutBounds.Block 74000 23
    (fastRoundedRows 74000 23 0 screenA100000Rows00000_16384) MomentAccumulator.empty
    screenA100000Boundary00000.lowSuffix screenA100000Boundary16384.highPrefix MomentAccumulator.empty :=
  screenA100000Block00000_16384.moments

end V8.RealModel.ScreenGrid
