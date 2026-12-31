import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows09984_10016 : List CellEndpoint := [
  ⟨3548869,3830016⟩,
  ⟨3548815,3829966⟩,
  ⟨3548762,3829917⟩,
  ⟨3548708,3829868⟩,
  ⟨3548655,3829818⟩,
  ⟨3548601,3829769⟩,
  ⟨3548547,3829720⟩,
  ⟨3548494,3829671⟩,
  ⟨3548440,3829621⟩,
  ⟨3548387,3829572⟩,
  ⟨3548333,3829523⟩,
  ⟨3548280,3829474⟩,
  ⟨3548226,3829424⟩,
  ⟨3548173,3829375⟩,
  ⟨3548119,3829326⟩,
  ⟨3548066,3829277⟩,
  ⟨3548012,3829227⟩,
  ⟨3547959,3829178⟩,
  ⟨3547905,3829129⟩,
  ⟨3547852,3829080⟩,
  ⟨3547798,3829031⟩,
  ⟨3547745,3828981⟩,
  ⟨3547691,3828932⟩,
  ⟨3547638,3828883⟩,
  ⟨3547584,3828834⟩,
  ⟨3547531,3828785⟩,
  ⟨3547477,3828735⟩,
  ⟨3547424,3828686⟩,
  ⟨3547370,3828637⟩,
  ⟨3547317,3828588⟩,
  ⟨3547263,3828539⟩,
  ⟨3547210,3828490⟩
]

theorem screenA268900Block09984_10016 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09984 screenA268900Boundary10016 screenA268900Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 9984 screenA268900Rows09984_10016 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows10016_10048 : List CellEndpoint := [
  ⟨3547157,3828440⟩,
  ⟨3547103,3828391⟩,
  ⟨3547050,3828342⟩,
  ⟨3546996,3828293⟩,
  ⟨3546943,3828244⟩,
  ⟨3546889,3828195⟩,
  ⟨3546836,3828146⟩,
  ⟨3546783,3828096⟩,
  ⟨3546729,3828047⟩,
  ⟨3546676,3827998⟩,
  ⟨3546622,3827949⟩,
  ⟨3546569,3827900⟩,
  ⟨3546516,3827851⟩,
  ⟨3546462,3827802⟩,
  ⟨3546409,3827753⟩,
  ⟨3546355,3827704⟩,
  ⟨3546302,3827655⟩,
  ⟨3546249,3827605⟩,
  ⟨3546195,3827556⟩,
  ⟨3546142,3827507⟩,
  ⟨3546089,3827458⟩,
  ⟨3546035,3827409⟩,
  ⟨3545982,3827360⟩,
  ⟨3545929,3827311⟩,
  ⟨3545875,3827262⟩,
  ⟨3545822,3827213⟩,
  ⟨3545769,3827164⟩,
  ⟨3545715,3827115⟩,
  ⟨3545662,3827066⟩,
  ⟨3545609,3827017⟩,
  ⟨3545555,3826968⟩,
  ⟨3545502,3826919⟩
]

theorem screenA268900Block10016_10048 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10016 screenA268900Boundary10048 screenA268900Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 10016 screenA268900Rows10016_10048 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows10048_10080 : List CellEndpoint := [
  ⟨3545449,3826870⟩,
  ⟨3545395,3826821⟩,
  ⟨3545342,3826772⟩,
  ⟨3545289,3826723⟩,
  ⟨3545236,3826674⟩,
  ⟨3545182,3826625⟩,
  ⟨3545129,3826576⟩,
  ⟨3545076,3826527⟩,
  ⟨3545022,3826478⟩,
  ⟨3544969,3826429⟩,
  ⟨3544916,3826380⟩,
  ⟨3544863,3826331⟩,
  ⟨3544809,3826282⟩,
  ⟨3544756,3826233⟩,
  ⟨3544703,3826184⟩,
  ⟨3544650,3826135⟩,
  ⟨3544596,3826086⟩,
  ⟨3544543,3826037⟩,
  ⟨3544490,3825988⟩,
  ⟨3544437,3825939⟩,
  ⟨3544384,3825890⟩,
  ⟨3544330,3825841⟩,
  ⟨3544277,3825792⟩,
  ⟨3544224,3825743⟩,
  ⟨3544171,3825695⟩,
  ⟨3544118,3825646⟩,
  ⟨3544064,3825597⟩,
  ⟨3544011,3825548⟩,
  ⟨3543958,3825499⟩,
  ⟨3543905,3825450⟩,
  ⟨3543852,3825401⟩,
  ⟨3543798,3825352⟩
]

theorem screenA268900Block10048_10080 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10048 screenA268900Boundary10080 screenA268900Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 10048 screenA268900Rows10048_10080 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows10080_10112 : List CellEndpoint := [
  ⟨3543745,3825303⟩,
  ⟨3543692,3825255⟩,
  ⟨3543639,3825206⟩,
  ⟨3543586,3825157⟩,
  ⟨3543533,3825108⟩,
  ⟨3543480,3825059⟩,
  ⟨3543426,3825010⟩,
  ⟨3543373,3824961⟩,
  ⟨3543320,3824913⟩,
  ⟨3543267,3824864⟩,
  ⟨3543214,3824815⟩,
  ⟨3543161,3824766⟩,
  ⟨3543108,3824717⟩,
  ⟨3543055,3824668⟩,
  ⟨3543001,3824620⟩,
  ⟨3542948,3824571⟩,
  ⟨3542895,3824522⟩,
  ⟨3542842,3824473⟩,
  ⟨3542789,3824424⟩,
  ⟨3542736,3824376⟩,
  ⟨3542683,3824327⟩,
  ⟨3542630,3824278⟩,
  ⟨3542577,3824229⟩,
  ⟨3542524,3824180⟩,
  ⟨3542471,3824132⟩,
  ⟨3542418,3824083⟩,
  ⟨3542364,3824034⟩,
  ⟨3542311,3823985⟩,
  ⟨3542258,3823937⟩,
  ⟨3542205,3823888⟩,
  ⟨3542152,3823839⟩,
  ⟨3542099,3823790⟩
]

theorem screenA268900Block10080_10112 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10080 screenA268900Boundary10112 screenA268900Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 10080 screenA268900Rows10080_10112 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows10112_10144 : List CellEndpoint := [
  ⟨3542046,3823742⟩,
  ⟨3541993,3823693⟩,
  ⟨3541940,3823644⟩,
  ⟨3541887,3823595⟩,
  ⟨3541834,3823547⟩,
  ⟨3541781,3823498⟩,
  ⟨3541728,3823449⟩,
  ⟨3541675,3823400⟩,
  ⟨3541622,3823352⟩,
  ⟨3541569,3823303⟩,
  ⟨3541516,3823254⟩,
  ⟨3541463,3823206⟩,
  ⟨3541410,3823157⟩,
  ⟨3541357,3823108⟩,
  ⟨3541304,3823060⟩,
  ⟨3541251,3823011⟩,
  ⟨3541198,3822962⟩,
  ⟨3541145,3822914⟩,
  ⟨3541092,3822865⟩,
  ⟨3541039,3822816⟩,
  ⟨3540986,3822768⟩,
  ⟨3540933,3822719⟩,
  ⟨3540881,3822670⟩,
  ⟨3540828,3822622⟩,
  ⟨3540775,3822573⟩,
  ⟨3540722,3822524⟩,
  ⟨3540669,3822476⟩,
  ⟨3540616,3822427⟩,
  ⟨3540563,3822378⟩,
  ⟨3540510,3822330⟩,
  ⟨3540457,3822281⟩,
  ⟨3540404,3822233⟩
]

theorem screenA268900Block10112_10144 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10112 screenA268900Boundary10144 screenA268900Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 10112 screenA268900Rows10112_10144 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows10144_10176 : List CellEndpoint := [
  ⟨3540351,3822184⟩,
  ⟨3540299,3822135⟩,
  ⟨3540246,3822087⟩,
  ⟨3540193,3822038⟩,
  ⟨3540140,3821990⟩,
  ⟨3540087,3821941⟩,
  ⟨3540034,3821892⟩,
  ⟨3539981,3821844⟩,
  ⟨3539928,3821795⟩,
  ⟨3539876,3821747⟩,
  ⟨3539823,3821698⟩,
  ⟨3539770,3821650⟩,
  ⟨3539717,3821601⟩,
  ⟨3539664,3821552⟩,
  ⟨3539611,3821504⟩,
  ⟨3539559,3821455⟩,
  ⟨3539506,3821407⟩,
  ⟨3539453,3821358⟩,
  ⟨3539400,3821310⟩,
  ⟨3539347,3821261⟩,
  ⟨3539294,3821213⟩,
  ⟨3539242,3821164⟩,
  ⟨3539189,3821116⟩,
  ⟨3539136,3821067⟩,
  ⟨3539083,3821019⟩,
  ⟨3539030,3820970⟩,
  ⟨3538978,3820922⟩,
  ⟨3538925,3820873⟩,
  ⟨3538872,3820825⟩,
  ⟨3538819,3820776⟩,
  ⟨3538767,3820728⟩,
  ⟨3538714,3820679⟩
]

theorem screenA268900Block10144_10176 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10144 screenA268900Boundary10176 screenA268900Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 10144 screenA268900Rows10144_10176 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows10176_10208 : List CellEndpoint := [
  ⟨3538661,3820631⟩,
  ⟨3538608,3820582⟩,
  ⟨3538556,3820534⟩,
  ⟨3538503,3820485⟩,
  ⟨3538450,3820437⟩,
  ⟨3538397,3820388⟩,
  ⟨3538345,3820340⟩,
  ⟨3538292,3820292⟩,
  ⟨3538239,3820243⟩,
  ⟨3538186,3820195⟩,
  ⟨3538134,3820146⟩,
  ⟨3538081,3820098⟩,
  ⟨3538028,3820049⟩,
  ⟨3537976,3820001⟩,
  ⟨3537923,3819953⟩,
  ⟨3537870,3819904⟩,
  ⟨3537817,3819856⟩,
  ⟨3537765,3819807⟩,
  ⟨3537712,3819759⟩,
  ⟨3537659,3819711⟩,
  ⟨3537607,3819662⟩,
  ⟨3537554,3819614⟩,
  ⟨3537501,3819565⟩,
  ⟨3537449,3819517⟩,
  ⟨3537396,3819469⟩,
  ⟨3537343,3819420⟩,
  ⟨3537291,3819372⟩,
  ⟨3537238,3819324⟩,
  ⟨3537185,3819275⟩,
  ⟨3537133,3819227⟩,
  ⟨3537080,3819179⟩,
  ⟨3537027,3819130⟩
]

theorem screenA268900Block10176_10208 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10176 screenA268900Boundary10208 screenA268900Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 10176 screenA268900Rows10176_10208 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows10208_10240 : List CellEndpoint := [
  ⟨3536975,3819082⟩,
  ⟨3536922,3819034⟩,
  ⟨3536870,3818985⟩,
  ⟨3536817,3818937⟩,
  ⟨3536764,3818889⟩,
  ⟨3536712,3818840⟩,
  ⟨3536659,3818792⟩,
  ⟨3536606,3818744⟩,
  ⟨3536554,3818695⟩,
  ⟨3536501,3818647⟩,
  ⟨3536449,3818599⟩,
  ⟨3536396,3818550⟩,
  ⟨3536344,3818502⟩,
  ⟨3536291,3818454⟩,
  ⟨3536238,3818406⟩,
  ⟨3536186,3818357⟩,
  ⟨3536133,3818309⟩,
  ⟨3536081,3818261⟩,
  ⟨3536028,3818213⟩,
  ⟨3535976,3818164⟩,
  ⟨3535923,3818116⟩,
  ⟨3535870,3818068⟩,
  ⟨3535818,3818020⟩,
  ⟨3535765,3817971⟩,
  ⟨3535713,3817923⟩,
  ⟨3535660,3817875⟩,
  ⟨3535608,3817827⟩,
  ⟨3535555,3817778⟩,
  ⟨3535503,3817730⟩,
  ⟨3535450,3817682⟩,
  ⟨3535398,3817634⟩,
  ⟨3535345,3817585⟩
]

theorem screenA268900Block10208_10240 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10208 screenA268900Boundary10240 screenA268900Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 10208 screenA268900Rows10208_10240 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows09984_10048 : List CellEndpoint := screenA268900Rows09984_10016++screenA268900Rows10016_10048
theorem screenA268900Block09984_10048 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09984 screenA268900Boundary10048 screenA268900Rows09984_10048 :=
  screenA268900Block09984_10016.append screenA268900Block10016_10048

def screenA268900Rows10048_10112 : List CellEndpoint := screenA268900Rows10048_10080++screenA268900Rows10080_10112
theorem screenA268900Block10048_10112 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10048 screenA268900Boundary10112 screenA268900Rows10048_10112 :=
  screenA268900Block10048_10080.append screenA268900Block10080_10112

def screenA268900Rows09984_10112 : List CellEndpoint := screenA268900Rows09984_10048++screenA268900Rows10048_10112
theorem screenA268900Block09984_10112 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09984 screenA268900Boundary10112 screenA268900Rows09984_10112 :=
  screenA268900Block09984_10048.append screenA268900Block10048_10112

def screenA268900Rows10112_10176 : List CellEndpoint := screenA268900Rows10112_10144++screenA268900Rows10144_10176
theorem screenA268900Block10112_10176 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10112 screenA268900Boundary10176 screenA268900Rows10112_10176 :=
  screenA268900Block10112_10144.append screenA268900Block10144_10176

def screenA268900Rows10176_10240 : List CellEndpoint := screenA268900Rows10176_10208++screenA268900Rows10208_10240
theorem screenA268900Block10176_10240 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10176 screenA268900Boundary10240 screenA268900Rows10176_10240 :=
  screenA268900Block10176_10208.append screenA268900Block10208_10240

def screenA268900Rows10112_10240 : List CellEndpoint := screenA268900Rows10112_10176++screenA268900Rows10176_10240
theorem screenA268900Block10112_10240 : GridCertificateBlock screenA268900Parameters screenA268900Boundary10112 screenA268900Boundary10240 screenA268900Rows10112_10240 :=
  screenA268900Block10112_10176.append screenA268900Block10176_10240

def screenA268900Rows09984_10240 : List CellEndpoint := screenA268900Rows09984_10112++screenA268900Rows10112_10240
theorem screenA268900Block09984_10240 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09984 screenA268900Boundary10240 screenA268900Rows09984_10240 :=
  screenA268900Block09984_10112.append screenA268900Block10112_10240

end V8.RealModel.ScreenGrid
