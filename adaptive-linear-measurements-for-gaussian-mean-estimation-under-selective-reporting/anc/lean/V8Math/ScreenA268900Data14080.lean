import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows14080_14112 : List CellEndpoint := [
  ⟨3358120,3657348⟩,
  ⟨3358079,3657312⟩,
  ⟨3358038,3657275⟩,
  ⟨3357997,3657239⟩,
  ⟨3357956,3657202⟩,
  ⟨3357915,3657166⟩,
  ⟨3357874,3657130⟩,
  ⟨3357833,3657093⟩,
  ⟨3357792,3657057⟩,
  ⟨3357751,3657020⟩,
  ⟨3357710,3656984⟩,
  ⟨3357669,3656948⟩,
  ⟨3357629,3656911⟩,
  ⟨3357588,3656875⟩,
  ⟨3357547,3656838⟩,
  ⟨3357506,3656802⟩,
  ⟨3357465,3656766⟩,
  ⟨3357424,3656729⟩,
  ⟨3357383,3656693⟩,
  ⟨3357342,3656657⟩,
  ⟨3357301,3656620⟩,
  ⟨3357260,3656584⟩,
  ⟨3357219,3656547⟩,
  ⟨3357178,3656511⟩,
  ⟨3357137,3656475⟩,
  ⟨3357096,3656438⟩,
  ⟨3357056,3656402⟩,
  ⟨3357015,3656366⟩,
  ⟨3356974,3656329⟩,
  ⟨3356933,3656293⟩,
  ⟨3356892,3656256⟩,
  ⟨3356851,3656220⟩
]

theorem screenA268900Block14080_14112 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14080 screenA268900Boundary14112 screenA268900Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 14080 screenA268900Rows14080_14112 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows14112_14144 : List CellEndpoint := [
  ⟨3356810,3656184⟩,
  ⟨3356769,3656147⟩,
  ⟨3356728,3656111⟩,
  ⟨3356687,3656075⟩,
  ⟨3356646,3656038⟩,
  ⟨3356606,3656002⟩,
  ⟨3356565,3655966⟩,
  ⟨3356524,3655929⟩,
  ⟨3356483,3655893⟩,
  ⟨3356442,3655857⟩,
  ⟨3356401,3655820⟩,
  ⟨3356360,3655784⟩,
  ⟨3356319,3655748⟩,
  ⟨3356279,3655711⟩,
  ⟨3356238,3655675⟩,
  ⟨3356197,3655639⟩,
  ⟨3356156,3655602⟩,
  ⟨3356115,3655566⟩,
  ⟨3356074,3655530⟩,
  ⟨3356033,3655494⟩,
  ⟨3355992,3655457⟩,
  ⟨3355952,3655421⟩,
  ⟨3355911,3655385⟩,
  ⟨3355870,3655348⟩,
  ⟨3355829,3655312⟩,
  ⟨3355788,3655276⟩,
  ⟨3355747,3655239⟩,
  ⟨3355706,3655203⟩,
  ⟨3355666,3655167⟩,
  ⟨3355625,3655131⟩,
  ⟨3355584,3655094⟩,
  ⟨3355543,3655058⟩
]

theorem screenA268900Block14112_14144 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14112 screenA268900Boundary14144 screenA268900Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 14112 screenA268900Rows14112_14144 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows14144_14176 : List CellEndpoint := [
  ⟨3355502,3655022⟩,
  ⟨3355461,3654985⟩,
  ⟨3355421,3654949⟩,
  ⟨3355380,3654913⟩,
  ⟨3355339,3654877⟩,
  ⟨3355298,3654840⟩,
  ⟨3355257,3654804⟩,
  ⟨3355216,3654768⟩,
  ⟨3355176,3654732⟩,
  ⟨3355135,3654695⟩,
  ⟨3355094,3654659⟩,
  ⟨3355053,3654623⟩,
  ⟨3355012,3654587⟩,
  ⟨3354972,3654550⟩,
  ⟨3354931,3654514⟩,
  ⟨3354890,3654478⟩,
  ⟨3354849,3654442⟩,
  ⟨3354808,3654405⟩,
  ⟨3354768,3654369⟩,
  ⟨3354727,3654333⟩,
  ⟨3354686,3654297⟩,
  ⟨3354645,3654260⟩,
  ⟨3354604,3654224⟩,
  ⟨3354564,3654188⟩,
  ⟨3354523,3654152⟩,
  ⟨3354482,3654116⟩,
  ⟨3354441,3654079⟩,
  ⟨3354401,3654043⟩,
  ⟨3354360,3654007⟩,
  ⟨3354319,3653971⟩,
  ⟨3354278,3653934⟩,
  ⟨3354238,3653898⟩
]

theorem screenA268900Block14144_14176 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14144 screenA268900Boundary14176 screenA268900Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 14144 screenA268900Rows14144_14176 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows14176_14208 : List CellEndpoint := [
  ⟨3354197,3653862⟩,
  ⟨3354156,3653826⟩,
  ⟨3354115,3653790⟩,
  ⟨3354074,3653753⟩,
  ⟨3354034,3653717⟩,
  ⟨3353993,3653681⟩,
  ⟨3353952,3653645⟩,
  ⟨3353911,3653609⟩,
  ⟨3353871,3653572⟩,
  ⟨3353830,3653536⟩,
  ⟨3353789,3653500⟩,
  ⟨3353749,3653464⟩,
  ⟨3353708,3653428⟩,
  ⟨3353667,3653392⟩,
  ⟨3353626,3653355⟩,
  ⟨3353586,3653319⟩,
  ⟨3353545,3653283⟩,
  ⟨3353504,3653247⟩,
  ⟨3353463,3653211⟩,
  ⟨3353423,3653175⟩,
  ⟨3353382,3653138⟩,
  ⟨3353341,3653102⟩,
  ⟨3353301,3653066⟩,
  ⟨3353260,3653030⟩,
  ⟨3353219,3652994⟩,
  ⟨3353178,3652958⟩,
  ⟨3353138,3652921⟩,
  ⟨3353097,3652885⟩,
  ⟨3353056,3652849⟩,
  ⟨3353016,3652813⟩,
  ⟨3352975,3652777⟩,
  ⟨3352934,3652741⟩
]

theorem screenA268900Block14176_14208 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14176 screenA268900Boundary14208 screenA268900Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 14176 screenA268900Rows14176_14208 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows14208_14240 : List CellEndpoint := [
  ⟨3352894,3652705⟩,
  ⟨3352853,3652668⟩,
  ⟨3352812,3652632⟩,
  ⟨3352771,3652596⟩,
  ⟨3352731,3652560⟩,
  ⟨3352690,3652524⟩,
  ⟨3352649,3652488⟩,
  ⟨3352609,3652452⟩,
  ⟨3352568,3652416⟩,
  ⟨3352527,3652380⟩,
  ⟨3352487,3652343⟩,
  ⟨3352446,3652307⟩,
  ⟨3352405,3652271⟩,
  ⟨3352365,3652235⟩,
  ⟨3352324,3652199⟩,
  ⟨3352283,3652163⟩,
  ⟨3352243,3652127⟩,
  ⟨3352202,3652091⟩,
  ⟨3352161,3652055⟩,
  ⟨3352121,3652018⟩,
  ⟨3352080,3651982⟩,
  ⟨3352039,3651946⟩,
  ⟨3351999,3651910⟩,
  ⟨3351958,3651874⟩,
  ⟨3351918,3651838⟩,
  ⟨3351877,3651802⟩,
  ⟨3351836,3651766⟩,
  ⟨3351796,3651730⟩,
  ⟨3351755,3651694⟩,
  ⟨3351714,3651658⟩,
  ⟨3351674,3651622⟩,
  ⟨3351633,3651586⟩
]

theorem screenA268900Block14208_14240 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14208 screenA268900Boundary14240 screenA268900Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 14208 screenA268900Rows14208_14240 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows14240_14272 : List CellEndpoint := [
  ⟨3351593,3651549⟩,
  ⟨3351552,3651513⟩,
  ⟨3351511,3651477⟩,
  ⟨3351471,3651441⟩,
  ⟨3351430,3651405⟩,
  ⟨3351389,3651369⟩,
  ⟨3351349,3651333⟩,
  ⟨3351308,3651297⟩,
  ⟨3351268,3651261⟩,
  ⟨3351227,3651225⟩,
  ⟨3351186,3651189⟩,
  ⟨3351146,3651153⟩,
  ⟨3351105,3651117⟩,
  ⟨3351065,3651081⟩,
  ⟨3351024,3651045⟩,
  ⟨3350983,3651009⟩,
  ⟨3350943,3650973⟩,
  ⟨3350902,3650937⟩,
  ⟨3350862,3650901⟩,
  ⟨3350821,3650865⟩,
  ⟨3350780,3650829⟩,
  ⟨3350740,3650793⟩,
  ⟨3350699,3650757⟩,
  ⟨3350659,3650721⟩,
  ⟨3350618,3650685⟩,
  ⟨3350578,3650649⟩,
  ⟨3350537,3650613⟩,
  ⟨3350496,3650577⟩,
  ⟨3350456,3650541⟩,
  ⟨3350415,3650505⟩,
  ⟨3350375,3650469⟩,
  ⟨3350334,3650433⟩
]

theorem screenA268900Block14240_14272 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14240 screenA268900Boundary14272 screenA268900Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 14240 screenA268900Rows14240_14272 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows14272_14304 : List CellEndpoint := [
  ⟨3350294,3650397⟩,
  ⟨3350253,3650361⟩,
  ⟨3350212,3650325⟩,
  ⟨3350172,3650289⟩,
  ⟨3350131,3650253⟩,
  ⟨3350091,3650217⟩,
  ⟨3350050,3650181⟩,
  ⟨3350010,3650145⟩,
  ⟨3349969,3650109⟩,
  ⟨3349929,3650073⟩,
  ⟨3349888,3650037⟩,
  ⟨3349848,3650001⟩,
  ⟨3349807,3649965⟩,
  ⟨3349766,3649929⟩,
  ⟨3349726,3649893⟩,
  ⟨3349685,3649857⟩,
  ⟨3349645,3649821⟩,
  ⟨3349604,3649785⟩,
  ⟨3349564,3649749⟩,
  ⟨3349523,3649713⟩,
  ⟨3349483,3649677⟩,
  ⟨3349442,3649641⟩,
  ⟨3349402,3649605⟩,
  ⟨3349361,3649569⟩,
  ⟨3349321,3649533⟩,
  ⟨3349280,3649497⟩,
  ⟨3349240,3649462⟩,
  ⟨3349199,3649426⟩,
  ⟨3349159,3649390⟩,
  ⟨3349118,3649354⟩,
  ⟨3349078,3649318⟩,
  ⟨3349037,3649282⟩
]

theorem screenA268900Block14272_14304 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14272 screenA268900Boundary14304 screenA268900Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 14272 screenA268900Rows14272_14304 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows14304_14336 : List CellEndpoint := [
  ⟨3348997,3649246⟩,
  ⟨3348956,3649210⟩,
  ⟨3348916,3649174⟩,
  ⟨3348875,3649138⟩,
  ⟨3348835,3649102⟩,
  ⟨3348794,3649066⟩,
  ⟨3348754,3649030⟩,
  ⟨3348714,3648995⟩,
  ⟨3348673,3648959⟩,
  ⟨3348633,3648923⟩,
  ⟨3348592,3648887⟩,
  ⟨3348552,3648851⟩,
  ⟨3348511,3648815⟩,
  ⟨3348471,3648779⟩,
  ⟨3348430,3648743⟩,
  ⟨3348390,3648707⟩,
  ⟨3348349,3648672⟩,
  ⟨3348309,3648636⟩,
  ⟨3348268,3648600⟩,
  ⟨3348228,3648564⟩,
  ⟨3348188,3648528⟩,
  ⟨3348147,3648492⟩,
  ⟨3348107,3648456⟩,
  ⟨3348066,3648420⟩,
  ⟨3348026,3648384⟩,
  ⟨3347985,3648349⟩,
  ⟨3347945,3648313⟩,
  ⟨3347905,3648277⟩,
  ⟨3347864,3648241⟩,
  ⟨3347824,3648205⟩,
  ⟨3347783,3648169⟩,
  ⟨3347743,3648133⟩
]

theorem screenA268900Block14304_14336 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14304 screenA268900Boundary14336 screenA268900Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 14304 screenA268900Rows14304_14336 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows14080_14144 : List CellEndpoint := screenA268900Rows14080_14112++screenA268900Rows14112_14144
theorem screenA268900Block14080_14144 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14080 screenA268900Boundary14144 screenA268900Rows14080_14144 :=
  screenA268900Block14080_14112.append screenA268900Block14112_14144

def screenA268900Rows14144_14208 : List CellEndpoint := screenA268900Rows14144_14176++screenA268900Rows14176_14208
theorem screenA268900Block14144_14208 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14144 screenA268900Boundary14208 screenA268900Rows14144_14208 :=
  screenA268900Block14144_14176.append screenA268900Block14176_14208

def screenA268900Rows14080_14208 : List CellEndpoint := screenA268900Rows14080_14144++screenA268900Rows14144_14208
theorem screenA268900Block14080_14208 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14080 screenA268900Boundary14208 screenA268900Rows14080_14208 :=
  screenA268900Block14080_14144.append screenA268900Block14144_14208

def screenA268900Rows14208_14272 : List CellEndpoint := screenA268900Rows14208_14240++screenA268900Rows14240_14272
theorem screenA268900Block14208_14272 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14208 screenA268900Boundary14272 screenA268900Rows14208_14272 :=
  screenA268900Block14208_14240.append screenA268900Block14240_14272

def screenA268900Rows14272_14336 : List CellEndpoint := screenA268900Rows14272_14304++screenA268900Rows14304_14336
theorem screenA268900Block14272_14336 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14272 screenA268900Boundary14336 screenA268900Rows14272_14336 :=
  screenA268900Block14272_14304.append screenA268900Block14304_14336

def screenA268900Rows14208_14336 : List CellEndpoint := screenA268900Rows14208_14272++screenA268900Rows14272_14336
theorem screenA268900Block14208_14336 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14208 screenA268900Boundary14336 screenA268900Rows14208_14336 :=
  screenA268900Block14208_14272.append screenA268900Block14272_14336

def screenA268900Rows14080_14336 : List CellEndpoint := screenA268900Rows14080_14208++screenA268900Rows14208_14336
theorem screenA268900Block14080_14336 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14080 screenA268900Boundary14336 screenA268900Rows14080_14336 :=
  screenA268900Block14080_14208.append screenA268900Block14208_14336

end V8.RealModel.ScreenGrid
