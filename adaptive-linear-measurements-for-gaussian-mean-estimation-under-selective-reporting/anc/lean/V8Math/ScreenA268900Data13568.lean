import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows13568_13600 : List CellEndpoint := [
  ⟨3379394,3676300⟩,
  ⟨3379352,3676262⟩,
  ⟨3379310,3676224⟩,
  ⟨3379268,3676187⟩,
  ⟨3379226,3676149⟩,
  ⟨3379184,3676112⟩,
  ⟨3379141,3676074⟩,
  ⟨3379099,3676036⟩,
  ⟨3379057,3675999⟩,
  ⟨3379015,3675961⟩,
  ⟨3378973,3675924⟩,
  ⟨3378931,3675886⟩,
  ⟨3378889,3675848⟩,
  ⟨3378847,3675811⟩,
  ⟨3378804,3675773⟩,
  ⟨3378762,3675736⟩,
  ⟨3378720,3675698⟩,
  ⟨3378678,3675660⟩,
  ⟨3378636,3675623⟩,
  ⟨3378594,3675585⟩,
  ⟨3378552,3675548⟩,
  ⟨3378510,3675510⟩,
  ⟨3378468,3675473⟩,
  ⟨3378426,3675435⟩,
  ⟨3378384,3675397⟩,
  ⟨3378341,3675360⟩,
  ⟨3378299,3675322⟩,
  ⟨3378257,3675285⟩,
  ⟨3378215,3675247⟩,
  ⟨3378173,3675210⟩,
  ⟨3378131,3675172⟩,
  ⟨3378089,3675135⟩
]

theorem screenA268900Block13568_13600 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13568 screenA268900Boundary13600 screenA268900Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 13568 screenA268900Rows13568_13600 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows13600_13632 : List CellEndpoint := [
  ⟨3378047,3675097⟩,
  ⟨3378005,3675060⟩,
  ⟨3377963,3675022⟩,
  ⟨3377921,3674984⟩,
  ⟨3377879,3674947⟩,
  ⟨3377837,3674909⟩,
  ⟨3377795,3674872⟩,
  ⟨3377752,3674834⟩,
  ⟨3377710,3674797⟩,
  ⟨3377668,3674759⟩,
  ⟨3377626,3674722⟩,
  ⟨3377584,3674684⟩,
  ⟨3377542,3674647⟩,
  ⟨3377500,3674609⟩,
  ⟨3377458,3674572⟩,
  ⟨3377416,3674534⟩,
  ⟨3377374,3674497⟩,
  ⟨3377332,3674459⟩,
  ⟨3377290,3674422⟩,
  ⟨3377248,3674384⟩,
  ⟨3377206,3674347⟩,
  ⟨3377164,3674309⟩,
  ⟨3377122,3674272⟩,
  ⟨3377080,3674234⟩,
  ⟨3377038,3674197⟩,
  ⟨3376996,3674159⟩,
  ⟨3376954,3674122⟩,
  ⟨3376912,3674084⟩,
  ⟨3376870,3674047⟩,
  ⟨3376828,3674009⟩,
  ⟨3376786,3673972⟩,
  ⟨3376744,3673934⟩
]

theorem screenA268900Block13600_13632 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13600 screenA268900Boundary13632 screenA268900Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 13600 screenA268900Rows13600_13632 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows13632_13664 : List CellEndpoint := [
  ⟨3376702,3673897⟩,
  ⟨3376660,3673859⟩,
  ⟨3376618,3673822⟩,
  ⟨3376576,3673784⟩,
  ⟨3376534,3673747⟩,
  ⟨3376492,3673710⟩,
  ⟨3376450,3673672⟩,
  ⟨3376408,3673635⟩,
  ⟨3376366,3673597⟩,
  ⟨3376324,3673560⟩,
  ⟨3376282,3673522⟩,
  ⟨3376240,3673485⟩,
  ⟨3376198,3673447⟩,
  ⟨3376156,3673410⟩,
  ⟨3376114,3673373⟩,
  ⟨3376072,3673335⟩,
  ⟨3376030,3673298⟩,
  ⟨3375988,3673260⟩,
  ⟨3375946,3673223⟩,
  ⟨3375904,3673185⟩,
  ⟨3375862,3673148⟩,
  ⟨3375821,3673111⟩,
  ⟨3375779,3673073⟩,
  ⟨3375737,3673036⟩,
  ⟨3375695,3672998⟩,
  ⟨3375653,3672961⟩,
  ⟨3375611,3672923⟩,
  ⟨3375569,3672886⟩,
  ⟨3375527,3672849⟩,
  ⟨3375485,3672811⟩,
  ⟨3375443,3672774⟩,
  ⟨3375401,3672736⟩
]

theorem screenA268900Block13632_13664 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13632 screenA268900Boundary13664 screenA268900Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 13632 screenA268900Rows13632_13664 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows13664_13696 : List CellEndpoint := [
  ⟨3375359,3672699⟩,
  ⟨3375317,3672662⟩,
  ⟨3375275,3672624⟩,
  ⟨3375234,3672587⟩,
  ⟨3375192,3672550⟩,
  ⟨3375150,3672512⟩,
  ⟨3375108,3672475⟩,
  ⟨3375066,3672437⟩,
  ⟨3375024,3672400⟩,
  ⟨3374982,3672363⟩,
  ⟨3374940,3672325⟩,
  ⟨3374898,3672288⟩,
  ⟨3374856,3672251⟩,
  ⟨3374815,3672213⟩,
  ⟨3374773,3672176⟩,
  ⟨3374731,3672139⟩,
  ⟨3374689,3672101⟩,
  ⟨3374647,3672064⟩,
  ⟨3374605,3672026⟩,
  ⟨3374563,3671989⟩,
  ⟨3374521,3671952⟩,
  ⟨3374480,3671914⟩,
  ⟨3374438,3671877⟩,
  ⟨3374396,3671840⟩,
  ⟨3374354,3671802⟩,
  ⟨3374312,3671765⟩,
  ⟨3374270,3671728⟩,
  ⟨3374228,3671690⟩,
  ⟨3374187,3671653⟩,
  ⟨3374145,3671616⟩,
  ⟨3374103,3671578⟩,
  ⟨3374061,3671541⟩
]

theorem screenA268900Block13664_13696 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13664 screenA268900Boundary13696 screenA268900Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 13664 screenA268900Rows13664_13696 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows13696_13728 : List CellEndpoint := [
  ⟨3374019,3671504⟩,
  ⟨3373977,3671467⟩,
  ⟨3373935,3671429⟩,
  ⟨3373894,3671392⟩,
  ⟨3373852,3671355⟩,
  ⟨3373810,3671317⟩,
  ⟨3373768,3671280⟩,
  ⟨3373726,3671243⟩,
  ⟨3373684,3671205⟩,
  ⟨3373643,3671168⟩,
  ⟨3373601,3671131⟩,
  ⟨3373559,3671094⟩,
  ⟨3373517,3671056⟩,
  ⟨3373475,3671019⟩,
  ⟨3373434,3670982⟩,
  ⟨3373392,3670944⟩,
  ⟨3373350,3670907⟩,
  ⟨3373308,3670870⟩,
  ⟨3373266,3670833⟩,
  ⟨3373225,3670795⟩,
  ⟨3373183,3670758⟩,
  ⟨3373141,3670721⟩,
  ⟨3373099,3670683⟩,
  ⟨3373057,3670646⟩,
  ⟨3373016,3670609⟩,
  ⟨3372974,3670572⟩,
  ⟨3372932,3670534⟩,
  ⟨3372890,3670497⟩,
  ⟨3372849,3670460⟩,
  ⟨3372807,3670423⟩,
  ⟨3372765,3670385⟩,
  ⟨3372723,3670348⟩
]

theorem screenA268900Block13696_13728 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13696 screenA268900Boundary13728 screenA268900Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 13696 screenA268900Rows13696_13728 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows13728_13760 : List CellEndpoint := [
  ⟨3372681,3670311⟩,
  ⟨3372640,3670274⟩,
  ⟨3372598,3670237⟩,
  ⟨3372556,3670199⟩,
  ⟨3372514,3670162⟩,
  ⟨3372473,3670125⟩,
  ⟨3372431,3670088⟩,
  ⟨3372389,3670050⟩,
  ⟨3372347,3670013⟩,
  ⟨3372306,3669976⟩,
  ⟨3372264,3669939⟩,
  ⟨3372222,3669902⟩,
  ⟨3372180,3669864⟩,
  ⟨3372139,3669827⟩,
  ⟨3372097,3669790⟩,
  ⟨3372055,3669753⟩,
  ⟨3372013,3669715⟩,
  ⟨3371972,3669678⟩,
  ⟨3371930,3669641⟩,
  ⟨3371888,3669604⟩,
  ⟨3371847,3669567⟩,
  ⟨3371805,3669530⟩,
  ⟨3371763,3669492⟩,
  ⟨3371721,3669455⟩,
  ⟨3371680,3669418⟩,
  ⟨3371638,3669381⟩,
  ⟨3371596,3669344⟩,
  ⟨3371555,3669306⟩,
  ⟨3371513,3669269⟩,
  ⟨3371471,3669232⟩,
  ⟨3371429,3669195⟩,
  ⟨3371388,3669158⟩
]

theorem screenA268900Block13728_13760 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13728 screenA268900Boundary13760 screenA268900Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 13728 screenA268900Rows13728_13760 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows13760_13792 : List CellEndpoint := [
  ⟨3371346,3669121⟩,
  ⟨3371304,3669083⟩,
  ⟨3371263,3669046⟩,
  ⟨3371221,3669009⟩,
  ⟨3371179,3668972⟩,
  ⟨3371138,3668935⟩,
  ⟨3371096,3668898⟩,
  ⟨3371054,3668861⟩,
  ⟨3371013,3668823⟩,
  ⟨3370971,3668786⟩,
  ⟨3370929,3668749⟩,
  ⟨3370887,3668712⟩,
  ⟨3370846,3668675⟩,
  ⟨3370804,3668638⟩,
  ⟨3370762,3668601⟩,
  ⟨3370721,3668563⟩,
  ⟨3370679,3668526⟩,
  ⟨3370637,3668489⟩,
  ⟨3370596,3668452⟩,
  ⟨3370554,3668415⟩,
  ⟨3370513,3668378⟩,
  ⟨3370471,3668341⟩,
  ⟨3370429,3668304⟩,
  ⟨3370388,3668266⟩,
  ⟨3370346,3668229⟩,
  ⟨3370304,3668192⟩,
  ⟨3370263,3668155⟩,
  ⟨3370221,3668118⟩,
  ⟨3370179,3668081⟩,
  ⟨3370138,3668044⟩,
  ⟨3370096,3668007⟩,
  ⟨3370055,3667970⟩
]

theorem screenA268900Block13760_13792 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13760 screenA268900Boundary13792 screenA268900Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 13760 screenA268900Rows13760_13792 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows13792_13824 : List CellEndpoint := [
  ⟨3370013,3667933⟩,
  ⟨3369971,3667896⟩,
  ⟨3369930,3667858⟩,
  ⟨3369888,3667821⟩,
  ⟨3369846,3667784⟩,
  ⟨3369805,3667747⟩,
  ⟨3369763,3667710⟩,
  ⟨3369722,3667673⟩,
  ⟨3369680,3667636⟩,
  ⟨3369638,3667599⟩,
  ⟨3369597,3667562⟩,
  ⟨3369555,3667525⟩,
  ⟨3369514,3667488⟩,
  ⟨3369472,3667451⟩,
  ⟨3369430,3667414⟩,
  ⟨3369389,3667377⟩,
  ⟨3369347,3667340⟩,
  ⟨3369306,3667302⟩,
  ⟨3369264,3667265⟩,
  ⟨3369222,3667228⟩,
  ⟨3369181,3667191⟩,
  ⟨3369139,3667154⟩,
  ⟨3369098,3667117⟩,
  ⟨3369056,3667080⟩,
  ⟨3369015,3667043⟩,
  ⟨3368973,3667006⟩,
  ⟨3368932,3666969⟩,
  ⟨3368890,3666932⟩,
  ⟨3368848,3666895⟩,
  ⟨3368807,3666858⟩,
  ⟨3368765,3666821⟩,
  ⟨3368724,3666784⟩
]

theorem screenA268900Block13792_13824 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13792 screenA268900Boundary13824 screenA268900Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 13792 screenA268900Rows13792_13824 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows13568_13632 : List CellEndpoint := screenA268900Rows13568_13600++screenA268900Rows13600_13632
theorem screenA268900Block13568_13632 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13568 screenA268900Boundary13632 screenA268900Rows13568_13632 :=
  screenA268900Block13568_13600.append screenA268900Block13600_13632

def screenA268900Rows13632_13696 : List CellEndpoint := screenA268900Rows13632_13664++screenA268900Rows13664_13696
theorem screenA268900Block13632_13696 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13632 screenA268900Boundary13696 screenA268900Rows13632_13696 :=
  screenA268900Block13632_13664.append screenA268900Block13664_13696

def screenA268900Rows13568_13696 : List CellEndpoint := screenA268900Rows13568_13632++screenA268900Rows13632_13696
theorem screenA268900Block13568_13696 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13568 screenA268900Boundary13696 screenA268900Rows13568_13696 :=
  screenA268900Block13568_13632.append screenA268900Block13632_13696

def screenA268900Rows13696_13760 : List CellEndpoint := screenA268900Rows13696_13728++screenA268900Rows13728_13760
theorem screenA268900Block13696_13760 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13696 screenA268900Boundary13760 screenA268900Rows13696_13760 :=
  screenA268900Block13696_13728.append screenA268900Block13728_13760

def screenA268900Rows13760_13824 : List CellEndpoint := screenA268900Rows13760_13792++screenA268900Rows13792_13824
theorem screenA268900Block13760_13824 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13760 screenA268900Boundary13824 screenA268900Rows13760_13824 :=
  screenA268900Block13760_13792.append screenA268900Block13792_13824

def screenA268900Rows13696_13824 : List CellEndpoint := screenA268900Rows13696_13760++screenA268900Rows13760_13824
theorem screenA268900Block13696_13824 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13696 screenA268900Boundary13824 screenA268900Rows13696_13824 :=
  screenA268900Block13696_13760.append screenA268900Block13760_13824

def screenA268900Rows13568_13824 : List CellEndpoint := screenA268900Rows13568_13696++screenA268900Rows13696_13824
theorem screenA268900Block13568_13824 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13568 screenA268900Boundary13824 screenA268900Rows13568_13824 :=
  screenA268900Block13568_13696.append screenA268900Block13696_13824

end V8.RealModel.ScreenGrid
