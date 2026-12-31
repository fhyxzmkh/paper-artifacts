import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows07936_07968 : List CellEndpoint := [
  ⟨3669164,3941545⟩,
  ⟨3669099,3941484⟩,
  ⟨3669034,3941424⟩,
  ⟨3668969,3941364⟩,
  ⟨3668905,3941303⟩,
  ⟨3668840,3941243⟩,
  ⟨3668775,3941182⟩,
  ⟨3668711,3941122⟩,
  ⟨3668646,3941062⟩,
  ⟨3668581,3941001⟩,
  ⟨3668516,3940941⟩,
  ⟨3668452,3940880⟩,
  ⟨3668387,3940820⟩,
  ⟨3668322,3940760⟩,
  ⟨3668258,3940699⟩,
  ⟨3668193,3940639⟩,
  ⟨3668128,3940579⟩,
  ⟨3668064,3940518⟩,
  ⟨3667999,3940458⟩,
  ⟨3667934,3940398⟩,
  ⟨3667870,3940338⟩,
  ⟨3667805,3940277⟩,
  ⟨3667740,3940217⟩,
  ⟨3667676,3940157⟩,
  ⟨3667611,3940096⟩,
  ⟨3667547,3940036⟩,
  ⟨3667482,3939976⟩,
  ⟨3667417,3939916⟩,
  ⟨3667353,3939855⟩,
  ⟨3667288,3939795⟩,
  ⟨3667224,3939735⟩,
  ⟨3667159,3939675⟩
]

theorem screenA268900Block07936_07968 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07936 screenA268900Boundary07968 screenA268900Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 7936 screenA268900Rows07936_07968 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows07968_08000 : List CellEndpoint := [
  ⟨3667095,3939614⟩,
  ⟨3667030,3939554⟩,
  ⟨3666966,3939494⟩,
  ⟨3666901,3939434⟩,
  ⟨3666836,3939374⟩,
  ⟨3666772,3939313⟩,
  ⟨3666707,3939253⟩,
  ⟨3666643,3939193⟩,
  ⟨3666578,3939133⟩,
  ⟨3666514,3939073⟩,
  ⟨3666449,3939013⟩,
  ⟨3666385,3938952⟩,
  ⟨3666321,3938892⟩,
  ⟨3666256,3938832⟩,
  ⟨3666192,3938772⟩,
  ⟨3666127,3938712⟩,
  ⟨3666063,3938652⟩,
  ⟨3665998,3938592⟩,
  ⟨3665934,3938531⟩,
  ⟨3665869,3938471⟩,
  ⟨3665805,3938411⟩,
  ⟨3665741,3938351⟩,
  ⟨3665676,3938291⟩,
  ⟨3665612,3938231⟩,
  ⟨3665547,3938171⟩,
  ⟨3665483,3938111⟩,
  ⟨3665419,3938051⟩,
  ⟨3665354,3937991⟩,
  ⟨3665290,3937931⟩,
  ⟨3665226,3937871⟩,
  ⟨3665161,3937811⟩,
  ⟨3665097,3937751⟩
]

theorem screenA268900Block07968_08000 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07968 screenA268900Boundary08000 screenA268900Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 7968 screenA268900Rows07968_08000 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows08000_08032 : List CellEndpoint := [
  ⟨3665033,3937691⟩,
  ⟨3664968,3937631⟩,
  ⟨3664904,3937571⟩,
  ⟨3664840,3937511⟩,
  ⟨3664775,3937451⟩,
  ⟨3664711,3937391⟩,
  ⟨3664647,3937331⟩,
  ⟨3664582,3937271⟩,
  ⟨3664518,3937211⟩,
  ⟨3664454,3937151⟩,
  ⟨3664390,3937091⟩,
  ⟨3664325,3937031⟩,
  ⟨3664261,3936971⟩,
  ⟨3664197,3936911⟩,
  ⟨3664132,3936851⟩,
  ⟨3664068,3936791⟩,
  ⟨3664004,3936732⟩,
  ⟨3663940,3936672⟩,
  ⟨3663876,3936612⟩,
  ⟨3663811,3936552⟩,
  ⟨3663747,3936492⟩,
  ⟨3663683,3936432⟩,
  ⟨3663619,3936372⟩,
  ⟨3663555,3936312⟩,
  ⟨3663490,3936253⟩,
  ⟨3663426,3936193⟩,
  ⟨3663362,3936133⟩,
  ⟨3663298,3936073⟩,
  ⟨3663234,3936013⟩,
  ⟨3663170,3935953⟩,
  ⟨3663105,3935894⟩,
  ⟨3663041,3935834⟩
]

theorem screenA268900Block08000_08032 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08000 screenA268900Boundary08032 screenA268900Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 8000 screenA268900Rows08000_08032 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows08032_08064 : List CellEndpoint := [
  ⟨3662977,3935774⟩,
  ⟨3662913,3935714⟩,
  ⟨3662849,3935654⟩,
  ⟨3662785,3935595⟩,
  ⟨3662721,3935535⟩,
  ⟨3662657,3935475⟩,
  ⟨3662593,3935415⟩,
  ⟨3662529,3935356⟩,
  ⟨3662464,3935296⟩,
  ⟨3662400,3935236⟩,
  ⟨3662336,3935176⟩,
  ⟨3662272,3935117⟩,
  ⟨3662208,3935057⟩,
  ⟨3662144,3934997⟩,
  ⟨3662080,3934938⟩,
  ⟨3662016,3934878⟩,
  ⟨3661952,3934818⟩,
  ⟨3661888,3934758⟩,
  ⟨3661824,3934699⟩,
  ⟨3661760,3934639⟩,
  ⟨3661696,3934579⟩,
  ⟨3661632,3934520⟩,
  ⟨3661568,3934460⟩,
  ⟨3661504,3934400⟩,
  ⟨3661440,3934341⟩,
  ⟨3661376,3934281⟩,
  ⟨3661312,3934222⟩,
  ⟨3661249,3934162⟩,
  ⟨3661185,3934102⟩,
  ⟨3661121,3934043⟩,
  ⟨3661057,3933983⟩,
  ⟨3660993,3933924⟩
]

theorem screenA268900Block08032_08064 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08032 screenA268900Boundary08064 screenA268900Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 8032 screenA268900Rows08032_08064 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows08064_08096 : List CellEndpoint := [
  ⟨3660929,3933864⟩,
  ⟨3660865,3933804⟩,
  ⟨3660801,3933745⟩,
  ⟨3660737,3933685⟩,
  ⟨3660673,3933626⟩,
  ⟨3660610,3933566⟩,
  ⟨3660546,3933507⟩,
  ⟨3660482,3933447⟩,
  ⟨3660418,3933388⟩,
  ⟨3660354,3933328⟩,
  ⟨3660290,3933268⟩,
  ⟨3660226,3933209⟩,
  ⟨3660163,3933149⟩,
  ⟨3660099,3933090⟩,
  ⟨3660035,3933030⟩,
  ⟨3659971,3932971⟩,
  ⟨3659907,3932911⟩,
  ⟨3659844,3932852⟩,
  ⟨3659780,3932793⟩,
  ⟨3659716,3932733⟩,
  ⟨3659652,3932674⟩,
  ⟨3659589,3932614⟩,
  ⟨3659525,3932555⟩,
  ⟨3659461,3932495⟩,
  ⟨3659397,3932436⟩,
  ⟨3659334,3932376⟩,
  ⟨3659270,3932317⟩,
  ⟨3659206,3932258⟩,
  ⟨3659142,3932198⟩,
  ⟨3659079,3932139⟩,
  ⟨3659015,3932079⟩,
  ⟨3658951,3932020⟩
]

theorem screenA268900Block08064_08096 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08064 screenA268900Boundary08096 screenA268900Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 8064 screenA268900Rows08064_08096 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows08096_08128 : List CellEndpoint := [
  ⟨3658888,3931961⟩,
  ⟨3658824,3931901⟩,
  ⟨3658760,3931842⟩,
  ⟨3658697,3931783⟩,
  ⟨3658633,3931723⟩,
  ⟨3658569,3931664⟩,
  ⟨3658506,3931605⟩,
  ⟨3658442,3931545⟩,
  ⟨3658378,3931486⟩,
  ⟨3658315,3931427⟩,
  ⟨3658251,3931367⟩,
  ⟨3658187,3931308⟩,
  ⟨3658124,3931249⟩,
  ⟨3658060,3931189⟩,
  ⟨3657997,3931130⟩,
  ⟨3657933,3931071⟩,
  ⟨3657869,3931012⟩,
  ⟨3657806,3930952⟩,
  ⟨3657742,3930893⟩,
  ⟨3657679,3930834⟩,
  ⟨3657615,3930775⟩,
  ⟨3657552,3930715⟩,
  ⟨3657488,3930656⟩,
  ⟨3657424,3930597⟩,
  ⟨3657361,3930538⟩,
  ⟨3657297,3930478⟩,
  ⟨3657234,3930419⟩,
  ⟨3657170,3930360⟩,
  ⟨3657107,3930301⟩,
  ⟨3657043,3930242⟩,
  ⟨3656980,3930182⟩,
  ⟨3656916,3930123⟩
]

theorem screenA268900Block08096_08128 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08096 screenA268900Boundary08128 screenA268900Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 8096 screenA268900Rows08096_08128 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows08128_08160 : List CellEndpoint := [
  ⟨3656853,3930064⟩,
  ⟨3656789,3930005⟩,
  ⟨3656726,3929946⟩,
  ⟨3656662,3929887⟩,
  ⟨3656599,3929828⟩,
  ⟨3656536,3929768⟩,
  ⟨3656472,3929709⟩,
  ⟨3656409,3929650⟩,
  ⟨3656345,3929591⟩,
  ⟨3656282,3929532⟩,
  ⟨3656218,3929473⟩,
  ⟨3656155,3929414⟩,
  ⟨3656092,3929355⟩,
  ⟨3656028,3929296⟩,
  ⟨3655965,3929236⟩,
  ⟨3655901,3929177⟩,
  ⟨3655838,3929118⟩,
  ⟨3655775,3929059⟩,
  ⟨3655711,3929000⟩,
  ⟨3655648,3928941⟩,
  ⟨3655585,3928882⟩,
  ⟨3655521,3928823⟩,
  ⟨3655458,3928764⟩,
  ⟨3655395,3928705⟩,
  ⟨3655331,3928646⟩,
  ⟨3655268,3928587⟩,
  ⟨3655205,3928528⟩,
  ⟨3655141,3928469⟩,
  ⟨3655078,3928410⟩,
  ⟨3655015,3928351⟩,
  ⟨3654951,3928292⟩,
  ⟨3654888,3928233⟩
]

theorem screenA268900Block08128_08160 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08128 screenA268900Boundary08160 screenA268900Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 8128 screenA268900Rows08128_08160 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows08160_08192 : List CellEndpoint := [
  ⟨3654825,3928174⟩,
  ⟨3654762,3928115⟩,
  ⟨3654698,3928056⟩,
  ⟨3654635,3927997⟩,
  ⟨3654572,3927938⟩,
  ⟨3654509,3927879⟩,
  ⟨3654445,3927821⟩,
  ⟨3654382,3927762⟩,
  ⟨3654319,3927703⟩,
  ⟨3654256,3927644⟩,
  ⟨3654193,3927585⟩,
  ⟨3654129,3927526⟩,
  ⟨3654066,3927467⟩,
  ⟨3654003,3927408⟩,
  ⟨3653940,3927349⟩,
  ⟨3653877,3927291⟩,
  ⟨3653813,3927232⟩,
  ⟨3653750,3927173⟩,
  ⟨3653687,3927114⟩,
  ⟨3653624,3927055⟩,
  ⟨3653561,3926996⟩,
  ⟨3653498,3926937⟩,
  ⟨3653435,3926879⟩,
  ⟨3653371,3926820⟩,
  ⟨3653308,3926761⟩,
  ⟨3653245,3926702⟩,
  ⟨3653182,3926643⟩,
  ⟨3653119,3926585⟩,
  ⟨3653056,3926526⟩,
  ⟨3652993,3926467⟩,
  ⟨3652930,3926408⟩,
  ⟨3652867,3926350⟩
]

theorem screenA268900Block08160_08192 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08160 screenA268900Boundary08192 screenA268900Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 8160 screenA268900Rows08160_08192 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows07936_08000 : List CellEndpoint := screenA268900Rows07936_07968++screenA268900Rows07968_08000
theorem screenA268900Block07936_08000 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07936 screenA268900Boundary08000 screenA268900Rows07936_08000 :=
  screenA268900Block07936_07968.append screenA268900Block07968_08000

def screenA268900Rows08000_08064 : List CellEndpoint := screenA268900Rows08000_08032++screenA268900Rows08032_08064
theorem screenA268900Block08000_08064 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08000 screenA268900Boundary08064 screenA268900Rows08000_08064 :=
  screenA268900Block08000_08032.append screenA268900Block08032_08064

def screenA268900Rows07936_08064 : List CellEndpoint := screenA268900Rows07936_08000++screenA268900Rows08000_08064
theorem screenA268900Block07936_08064 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07936 screenA268900Boundary08064 screenA268900Rows07936_08064 :=
  screenA268900Block07936_08000.append screenA268900Block08000_08064

def screenA268900Rows08064_08128 : List CellEndpoint := screenA268900Rows08064_08096++screenA268900Rows08096_08128
theorem screenA268900Block08064_08128 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08064 screenA268900Boundary08128 screenA268900Rows08064_08128 :=
  screenA268900Block08064_08096.append screenA268900Block08096_08128

def screenA268900Rows08128_08192 : List CellEndpoint := screenA268900Rows08128_08160++screenA268900Rows08160_08192
theorem screenA268900Block08128_08192 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08128 screenA268900Boundary08192 screenA268900Rows08128_08192 :=
  screenA268900Block08128_08160.append screenA268900Block08160_08192

def screenA268900Rows08064_08192 : List CellEndpoint := screenA268900Rows08064_08128++screenA268900Rows08128_08192
theorem screenA268900Block08064_08192 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08064 screenA268900Boundary08192 screenA268900Rows08064_08192 :=
  screenA268900Block08064_08128.append screenA268900Block08128_08192

def screenA268900Rows07936_08192 : List CellEndpoint := screenA268900Rows07936_08064++screenA268900Rows08064_08192
theorem screenA268900Block07936_08192 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07936 screenA268900Boundary08192 screenA268900Rows07936_08192 :=
  screenA268900Block07936_08064.append screenA268900Block08064_08192

end V8.RealModel.ScreenGrid
