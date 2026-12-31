import V8Math.ScreenA322300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA322300Rows06656_06688 : List CellEndpoint := [
  ⟨3806737,4070566⟩,
  ⟨3806662,4070496⟩,
  ⟨3806588,4070426⟩,
  ⟨3806513,4070356⟩,
  ⟨3806439,4070286⟩,
  ⟨3806364,4070216⟩,
  ⟨3806290,4070146⟩,
  ⟨3806216,4070076⟩,
  ⟨3806141,4070006⟩,
  ⟨3806067,4069936⟩,
  ⟨3805992,4069866⟩,
  ⟨3805918,4069796⟩,
  ⟨3805844,4069726⟩,
  ⟨3805769,4069657⟩,
  ⟨3805695,4069587⟩,
  ⟨3805621,4069517⟩,
  ⟨3805546,4069447⟩,
  ⟨3805472,4069377⟩,
  ⟨3805398,4069307⟩,
  ⟨3805323,4069237⟩,
  ⟨3805249,4069168⟩,
  ⟨3805175,4069098⟩,
  ⟨3805101,4069028⟩,
  ⟨3805026,4068958⟩,
  ⟨3804952,4068889⟩,
  ⟨3804878,4068819⟩,
  ⟨3804804,4068749⟩,
  ⟨3804729,4068679⟩,
  ⟨3804655,4068610⟩,
  ⟨3804581,4068540⟩,
  ⟨3804507,4068470⟩,
  ⟨3804433,4068400⟩
]

theorem screenA322300Block06656_06688 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06656 screenA322300Boundary06688 screenA322300Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 6656 screenA322300Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows06688_06720 : List CellEndpoint := [
  ⟨3804358,4068331⟩,
  ⟨3804284,4068261⟩,
  ⟨3804210,4068191⟩,
  ⟨3804136,4068122⟩,
  ⟨3804062,4068052⟩,
  ⟨3803988,4067982⟩,
  ⟨3803914,4067913⟩,
  ⟨3803840,4067843⟩,
  ⟨3803766,4067773⟩,
  ⟨3803691,4067704⟩,
  ⟨3803617,4067634⟩,
  ⟨3803543,4067565⟩,
  ⟨3803469,4067495⟩,
  ⟨3803395,4067425⟩,
  ⟨3803321,4067356⟩,
  ⟨3803247,4067286⟩,
  ⟨3803173,4067217⟩,
  ⟨3803099,4067147⟩,
  ⟨3803025,4067078⟩,
  ⟨3802951,4067008⟩,
  ⟨3802877,4066939⟩,
  ⟨3802803,4066869⟩,
  ⟨3802729,4066800⟩,
  ⟨3802655,4066730⟩,
  ⟨3802581,4066661⟩,
  ⟨3802507,4066591⟩,
  ⟨3802434,4066522⟩,
  ⟨3802360,4066452⟩,
  ⟨3802286,4066383⟩,
  ⟨3802212,4066313⟩,
  ⟨3802138,4066244⟩,
  ⟨3802064,4066175⟩
]

theorem screenA322300Block06688_06720 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06688 screenA322300Boundary06720 screenA322300Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 6688 screenA322300Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows06720_06752 : List CellEndpoint := [
  ⟨3801990,4066105⟩,
  ⟨3801916,4066036⟩,
  ⟨3801843,4065966⟩,
  ⟨3801769,4065897⟩,
  ⟨3801695,4065828⟩,
  ⟨3801621,4065758⟩,
  ⟨3801547,4065689⟩,
  ⟨3801474,4065620⟩,
  ⟨3801400,4065550⟩,
  ⟨3801326,4065481⟩,
  ⟨3801252,4065412⟩,
  ⟨3801178,4065342⟩,
  ⟨3801105,4065273⟩,
  ⟨3801031,4065204⟩,
  ⟨3800957,4065135⟩,
  ⟨3800884,4065065⟩,
  ⟨3800810,4064996⟩,
  ⟨3800736,4064927⟩,
  ⟨3800662,4064858⟩,
  ⟨3800589,4064788⟩,
  ⟨3800515,4064719⟩,
  ⟨3800441,4064650⟩,
  ⟨3800368,4064581⟩,
  ⟨3800294,4064512⟩,
  ⟨3800221,4064442⟩,
  ⟨3800147,4064373⟩,
  ⟨3800073,4064304⟩,
  ⟨3800000,4064235⟩,
  ⟨3799926,4064166⟩,
  ⟨3799852,4064097⟩,
  ⟨3799779,4064027⟩,
  ⟨3799705,4063958⟩
]

theorem screenA322300Block06720_06752 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06720 screenA322300Boundary06752 screenA322300Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 6720 screenA322300Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows06752_06784 : List CellEndpoint := [
  ⟨3799632,4063889⟩,
  ⟨3799558,4063820⟩,
  ⟨3799485,4063751⟩,
  ⟨3799411,4063682⟩,
  ⟨3799338,4063613⟩,
  ⟨3799264,4063544⟩,
  ⟨3799191,4063475⟩,
  ⟨3799117,4063406⟩,
  ⟨3799044,4063337⟩,
  ⟨3798970,4063268⟩,
  ⟨3798897,4063199⟩,
  ⟨3798823,4063130⟩,
  ⟨3798750,4063061⟩,
  ⟨3798676,4062992⟩,
  ⟨3798603,4062923⟩,
  ⟨3798530,4062854⟩,
  ⟨3798456,4062785⟩,
  ⟨3798383,4062716⟩,
  ⟨3798309,4062647⟩,
  ⟨3798236,4062578⟩,
  ⟨3798163,4062509⟩,
  ⟨3798089,4062440⟩,
  ⟨3798016,4062371⟩,
  ⟨3797943,4062302⟩,
  ⟨3797869,4062233⟩,
  ⟨3797796,4062165⟩,
  ⟨3797723,4062096⟩,
  ⟨3797649,4062027⟩,
  ⟨3797576,4061958⟩,
  ⟨3797503,4061889⟩,
  ⟨3797429,4061820⟩,
  ⟨3797356,4061751⟩
]

theorem screenA322300Block06752_06784 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06752 screenA322300Boundary06784 screenA322300Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 6752 screenA322300Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows06784_06816 : List CellEndpoint := [
  ⟨3797283,4061683⟩,
  ⟨3797210,4061614⟩,
  ⟨3797136,4061545⟩,
  ⟨3797063,4061476⟩,
  ⟨3796990,4061407⟩,
  ⟨3796917,4061339⟩,
  ⟨3796844,4061270⟩,
  ⟨3796770,4061201⟩,
  ⟨3796697,4061132⟩,
  ⟨3796624,4061064⟩,
  ⟨3796551,4060995⟩,
  ⟨3796478,4060926⟩,
  ⟨3796405,4060858⟩,
  ⟨3796331,4060789⟩,
  ⟨3796258,4060720⟩,
  ⟨3796185,4060652⟩,
  ⟨3796112,4060583⟩,
  ⟨3796039,4060514⟩,
  ⟨3795966,4060446⟩,
  ⟨3795893,4060377⟩,
  ⟨3795820,4060308⟩,
  ⟨3795747,4060240⟩,
  ⟨3795674,4060171⟩,
  ⟨3795601,4060102⟩,
  ⟨3795528,4060034⟩,
  ⟨3795455,4059965⟩,
  ⟨3795382,4059897⟩,
  ⟨3795309,4059828⟩,
  ⟨3795236,4059760⟩,
  ⟨3795163,4059691⟩,
  ⟨3795090,4059622⟩,
  ⟨3795017,4059554⟩
]

theorem screenA322300Block06784_06816 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06784 screenA322300Boundary06816 screenA322300Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 6784 screenA322300Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows06816_06848 : List CellEndpoint := [
  ⟨3794944,4059485⟩,
  ⟨3794871,4059417⟩,
  ⟨3794798,4059348⟩,
  ⟨3794725,4059280⟩,
  ⟨3794652,4059211⟩,
  ⟨3794579,4059143⟩,
  ⟨3794506,4059074⟩,
  ⟨3794433,4059006⟩,
  ⟨3794361,4058938⟩,
  ⟨3794288,4058869⟩,
  ⟨3794215,4058801⟩,
  ⟨3794142,4058732⟩,
  ⟨3794069,4058664⟩,
  ⟨3793996,4058595⟩,
  ⟨3793923,4058527⟩,
  ⟨3793851,4058459⟩,
  ⟨3793778,4058390⟩,
  ⟨3793705,4058322⟩,
  ⟨3793632,4058253⟩,
  ⟨3793560,4058185⟩,
  ⟨3793487,4058117⟩,
  ⟨3793414,4058048⟩,
  ⟨3793341,4057980⟩,
  ⟨3793268,4057912⟩,
  ⟨3793196,4057843⟩,
  ⟨3793123,4057775⟩,
  ⟨3793050,4057707⟩,
  ⟨3792978,4057639⟩,
  ⟨3792905,4057570⟩,
  ⟨3792832,4057502⟩,
  ⟨3792760,4057434⟩,
  ⟨3792687,4057366⟩
]

theorem screenA322300Block06816_06848 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06816 screenA322300Boundary06848 screenA322300Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 6816 screenA322300Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows06848_06880 : List CellEndpoint := [
  ⟨3792614,4057297⟩,
  ⟨3792542,4057229⟩,
  ⟨3792469,4057161⟩,
  ⟨3792396,4057093⟩,
  ⟨3792324,4057024⟩,
  ⟨3792251,4056956⟩,
  ⟨3792178,4056888⟩,
  ⟨3792106,4056820⟩,
  ⟨3792033,4056752⟩,
  ⟨3791961,4056684⟩,
  ⟨3791888,4056615⟩,
  ⟨3791816,4056547⟩,
  ⟨3791743,4056479⟩,
  ⟨3791670,4056411⟩,
  ⟨3791598,4056343⟩,
  ⟨3791525,4056275⟩,
  ⟨3791453,4056207⟩,
  ⟨3791380,4056139⟩,
  ⟨3791308,4056071⟩,
  ⟨3791235,4056003⟩,
  ⟨3791163,4055934⟩,
  ⟨3791090,4055866⟩,
  ⟨3791018,4055798⟩,
  ⟨3790946,4055730⟩,
  ⟨3790873,4055662⟩,
  ⟨3790801,4055594⟩,
  ⟨3790728,4055526⟩,
  ⟨3790656,4055458⟩,
  ⟨3790583,4055390⟩,
  ⟨3790511,4055322⟩,
  ⟨3790439,4055254⟩,
  ⟨3790366,4055186⟩
]

theorem screenA322300Block06848_06880 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06848 screenA322300Boundary06880 screenA322300Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 6848 screenA322300Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows06880_06912 : List CellEndpoint := [
  ⟨3790294,4055118⟩,
  ⟨3790222,4055050⟩,
  ⟨3790149,4054983⟩,
  ⟨3790077,4054915⟩,
  ⟨3790005,4054847⟩,
  ⟨3789932,4054779⟩,
  ⟨3789860,4054711⟩,
  ⟨3789788,4054643⟩,
  ⟨3789715,4054575⟩,
  ⟨3789643,4054507⟩,
  ⟨3789571,4054439⟩,
  ⟨3789498,4054372⟩,
  ⟨3789426,4054304⟩,
  ⟨3789354,4054236⟩,
  ⟨3789282,4054168⟩,
  ⟨3789209,4054100⟩,
  ⟨3789137,4054032⟩,
  ⟨3789065,4053965⟩,
  ⟨3788993,4053897⟩,
  ⟨3788921,4053829⟩,
  ⟨3788848,4053761⟩,
  ⟨3788776,4053693⟩,
  ⟨3788704,4053626⟩,
  ⟨3788632,4053558⟩,
  ⟨3788560,4053490⟩,
  ⟨3788488,4053422⟩,
  ⟨3788416,4053355⟩,
  ⟨3788343,4053287⟩,
  ⟨3788271,4053219⟩,
  ⟨3788199,4053152⟩,
  ⟨3788127,4053084⟩,
  ⟨3788055,4053016⟩
]

theorem screenA322300Block06880_06912 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06880 screenA322300Boundary06912 screenA322300Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 6880 screenA322300Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows06912_06944 : List CellEndpoint := [
  ⟨3787983,4052949⟩,
  ⟨3787911,4052881⟩,
  ⟨3787839,4052813⟩,
  ⟨3787767,4052746⟩,
  ⟨3787695,4052678⟩,
  ⟨3787623,4052610⟩,
  ⟨3787551,4052543⟩,
  ⟨3787479,4052475⟩,
  ⟨3787407,4052408⟩,
  ⟨3787335,4052340⟩,
  ⟨3787263,4052272⟩,
  ⟨3787191,4052205⟩,
  ⟨3787119,4052137⟩,
  ⟨3787047,4052070⟩,
  ⟨3786975,4052002⟩,
  ⟨3786903,4051935⟩,
  ⟨3786831,4051867⟩,
  ⟨3786759,4051800⟩,
  ⟨3786687,4051732⟩,
  ⟨3786615,4051664⟩,
  ⟨3786543,4051597⟩,
  ⟨3786472,4051529⟩,
  ⟨3786400,4051462⟩,
  ⟨3786328,4051395⟩,
  ⟨3786256,4051327⟩,
  ⟨3786184,4051260⟩,
  ⟨3786112,4051192⟩,
  ⟨3786040,4051125⟩,
  ⟨3785969,4051057⟩,
  ⟨3785897,4050990⟩,
  ⟨3785825,4050922⟩,
  ⟨3785753,4050855⟩
]

theorem screenA322300Block06912_06944 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06912 screenA322300Boundary06944 screenA322300Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 6912 screenA322300Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows06944_06976 : List CellEndpoint := [
  ⟨3785682,4050788⟩,
  ⟨3785610,4050720⟩,
  ⟨3785538,4050653⟩,
  ⟨3785466,4050586⟩,
  ⟨3785394,4050518⟩,
  ⟨3785323,4050451⟩,
  ⟨3785251,4050384⟩,
  ⟨3785179,4050316⟩,
  ⟨3785108,4050249⟩,
  ⟨3785036,4050182⟩,
  ⟨3784964,4050114⟩,
  ⟨3784892,4050047⟩,
  ⟨3784821,4049980⟩,
  ⟨3784749,4049912⟩,
  ⟨3784677,4049845⟩,
  ⟨3784606,4049778⟩,
  ⟨3784534,4049711⟩,
  ⟨3784463,4049643⟩,
  ⟨3784391,4049576⟩,
  ⟨3784319,4049509⟩,
  ⟨3784248,4049442⟩,
  ⟨3784176,4049374⟩,
  ⟨3784104,4049307⟩,
  ⟨3784033,4049240⟩,
  ⟨3783961,4049173⟩,
  ⟨3783890,4049106⟩,
  ⟨3783818,4049039⟩,
  ⟨3783747,4048971⟩,
  ⟨3783675,4048904⟩,
  ⟨3783604,4048837⟩,
  ⟨3783532,4048770⟩,
  ⟨3783461,4048703⟩
]

theorem screenA322300Block06944_06976 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06944 screenA322300Boundary06976 screenA322300Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 6944 screenA322300Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows06976_07008 : List CellEndpoint := [
  ⟨3783389,4048636⟩,
  ⟨3783318,4048569⟩,
  ⟨3783246,4048502⟩,
  ⟨3783175,4048434⟩,
  ⟨3783103,4048367⟩,
  ⟨3783032,4048300⟩,
  ⟨3782960,4048233⟩,
  ⟨3782889,4048166⟩,
  ⟨3782817,4048099⟩,
  ⟨3782746,4048032⟩,
  ⟨3782674,4047965⟩,
  ⟨3782603,4047898⟩,
  ⟨3782532,4047831⟩,
  ⟨3782460,4047764⟩,
  ⟨3782389,4047697⟩,
  ⟨3782318,4047630⟩,
  ⟨3782246,4047563⟩,
  ⟨3782175,4047496⟩,
  ⟨3782103,4047429⟩,
  ⟨3782032,4047362⟩,
  ⟨3781961,4047295⟩,
  ⟨3781889,4047228⟩,
  ⟨3781818,4047161⟩,
  ⟨3781747,4047094⟩,
  ⟨3781676,4047028⟩,
  ⟨3781604,4046961⟩,
  ⟨3781533,4046894⟩,
  ⟨3781462,4046827⟩,
  ⟨3781391,4046760⟩,
  ⟨3781319,4046693⟩,
  ⟨3781248,4046626⟩,
  ⟨3781177,4046559⟩
]

theorem screenA322300Block06976_07008 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06976 screenA322300Boundary07008 screenA322300Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 6976 screenA322300Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows07008_07040 : List CellEndpoint := [
  ⟨3781106,4046493⟩,
  ⟨3781034,4046426⟩,
  ⟨3780963,4046359⟩,
  ⟨3780892,4046292⟩,
  ⟨3780821,4046225⟩,
  ⟨3780750,4046159⟩,
  ⟨3780678,4046092⟩,
  ⟨3780607,4046025⟩,
  ⟨3780536,4045958⟩,
  ⟨3780465,4045891⟩,
  ⟨3780394,4045825⟩,
  ⟨3780323,4045758⟩,
  ⟨3780252,4045691⟩,
  ⟨3780181,4045624⟩,
  ⟨3780109,4045558⟩,
  ⟨3780038,4045491⟩,
  ⟨3779967,4045424⟩,
  ⟨3779896,4045358⟩,
  ⟨3779825,4045291⟩,
  ⟨3779754,4045224⟩,
  ⟨3779683,4045158⟩,
  ⟨3779612,4045091⟩,
  ⟨3779541,4045024⟩,
  ⟨3779470,4044958⟩,
  ⟨3779399,4044891⟩,
  ⟨3779328,4044824⟩,
  ⟨3779257,4044758⟩,
  ⟨3779186,4044691⟩,
  ⟨3779115,4044625⟩,
  ⟨3779044,4044558⟩,
  ⟨3778973,4044491⟩,
  ⟨3778902,4044425⟩
]

theorem screenA322300Block07008_07040 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07008 screenA322300Boundary07040 screenA322300Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 7008 screenA322300Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows07040_07072 : List CellEndpoint := [
  ⟨3778831,4044358⟩,
  ⟨3778760,4044292⟩,
  ⟨3778689,4044225⟩,
  ⟨3778619,4044159⟩,
  ⟨3778548,4044092⟩,
  ⟨3778477,4044025⟩,
  ⟨3778406,4043959⟩,
  ⟨3778335,4043892⟩,
  ⟨3778264,4043826⟩,
  ⟨3778193,4043759⟩,
  ⟨3778122,4043693⟩,
  ⟨3778052,4043626⟩,
  ⟨3777981,4043560⟩,
  ⟨3777910,4043494⟩,
  ⟨3777839,4043427⟩,
  ⟨3777768,4043361⟩,
  ⟨3777698,4043294⟩,
  ⟨3777627,4043228⟩,
  ⟨3777556,4043161⟩,
  ⟨3777485,4043095⟩,
  ⟨3777414,4043029⟩,
  ⟨3777344,4042962⟩,
  ⟨3777273,4042896⟩,
  ⟨3777202,4042829⟩,
  ⟨3777131,4042763⟩,
  ⟨3777061,4042697⟩,
  ⟨3776990,4042630⟩,
  ⟨3776919,4042564⟩,
  ⟨3776849,4042498⟩,
  ⟨3776778,4042431⟩,
  ⟨3776707,4042365⟩,
  ⟨3776637,4042299⟩
]

theorem screenA322300Block07040_07072 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07040 screenA322300Boundary07072 screenA322300Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 7040 screenA322300Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows07072_07104 : List CellEndpoint := [
  ⟨3776566,4042232⟩,
  ⟨3776495,4042166⟩,
  ⟨3776425,4042100⟩,
  ⟨3776354,4042034⟩,
  ⟨3776283,4041967⟩,
  ⟨3776213,4041901⟩,
  ⟨3776142,4041835⟩,
  ⟨3776072,4041769⟩,
  ⟨3776001,4041702⟩,
  ⟨3775930,4041636⟩,
  ⟨3775860,4041570⟩,
  ⟨3775789,4041504⟩,
  ⟨3775719,4041438⟩,
  ⟨3775648,4041371⟩,
  ⟨3775578,4041305⟩,
  ⟨3775507,4041239⟩,
  ⟨3775436,4041173⟩,
  ⟨3775366,4041107⟩,
  ⟨3775295,4041040⟩,
  ⟨3775225,4040974⟩,
  ⟨3775154,4040908⟩,
  ⟨3775084,4040842⟩,
  ⟨3775014,4040776⟩,
  ⟨3774943,4040710⟩,
  ⟨3774873,4040644⟩,
  ⟨3774802,4040578⟩,
  ⟨3774732,4040512⟩,
  ⟨3774661,4040446⟩,
  ⟨3774591,4040379⟩,
  ⟨3774520,4040313⟩,
  ⟨3774450,4040247⟩,
  ⟨3774380,4040181⟩
]

theorem screenA322300Block07072_07104 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07072 screenA322300Boundary07104 screenA322300Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 7072 screenA322300Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows07104_07136 : List CellEndpoint := [
  ⟨3774309,4040115⟩,
  ⟨3774239,4040049⟩,
  ⟨3774169,4039983⟩,
  ⟨3774098,4039917⟩,
  ⟨3774028,4039851⟩,
  ⟨3773957,4039785⟩,
  ⟨3773887,4039719⟩,
  ⟨3773817,4039653⟩,
  ⟨3773746,4039587⟩,
  ⟨3773676,4039521⟩,
  ⟨3773606,4039455⟩,
  ⟨3773536,4039389⟩,
  ⟨3773465,4039324⟩,
  ⟨3773395,4039258⟩,
  ⟨3773325,4039192⟩,
  ⟨3773254,4039126⟩,
  ⟨3773184,4039060⟩,
  ⟨3773114,4038994⟩,
  ⟨3773044,4038928⟩,
  ⟨3772974,4038862⟩,
  ⟨3772903,4038796⟩,
  ⟨3772833,4038731⟩,
  ⟨3772763,4038665⟩,
  ⟨3772693,4038599⟩,
  ⟨3772623,4038533⟩,
  ⟨3772552,4038467⟩,
  ⟨3772482,4038401⟩,
  ⟨3772412,4038336⟩,
  ⟨3772342,4038270⟩,
  ⟨3772272,4038204⟩,
  ⟨3772202,4038138⟩,
  ⟨3772132,4038072⟩
]

theorem screenA322300Block07104_07136 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07104 screenA322300Boundary07136 screenA322300Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 7104 screenA322300Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows07136_07168 : List CellEndpoint := [
  ⟨3772061,4038007⟩,
  ⟨3771991,4037941⟩,
  ⟨3771921,4037875⟩,
  ⟨3771851,4037809⟩,
  ⟨3771781,4037744⟩,
  ⟨3771711,4037678⟩,
  ⟨3771641,4037612⟩,
  ⟨3771571,4037547⟩,
  ⟨3771501,4037481⟩,
  ⟨3771431,4037415⟩,
  ⟨3771361,4037349⟩,
  ⟨3771291,4037284⟩,
  ⟨3771221,4037218⟩,
  ⟨3771151,4037152⟩,
  ⟨3771081,4037087⟩,
  ⟨3771011,4037021⟩,
  ⟨3770941,4036956⟩,
  ⟨3770871,4036890⟩,
  ⟨3770801,4036824⟩,
  ⟨3770731,4036759⟩,
  ⟨3770661,4036693⟩,
  ⟨3770591,4036627⟩,
  ⟨3770521,4036562⟩,
  ⟨3770451,4036496⟩,
  ⟨3770381,4036431⟩,
  ⟨3770311,4036365⟩,
  ⟨3770242,4036300⟩,
  ⟨3770172,4036234⟩,
  ⟨3770102,4036169⟩,
  ⟨3770032,4036103⟩,
  ⟨3769962,4036037⟩,
  ⟨3769892,4035972⟩
]

theorem screenA322300Block07136_07168 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07136 screenA322300Boundary07168 screenA322300Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 7136 screenA322300Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows06656_06720 : List CellEndpoint := screenA322300Rows06656_06688++screenA322300Rows06688_06720
theorem screenA322300Block06656_06720 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06656 screenA322300Boundary06720 screenA322300Rows06656_06720 :=
  screenA322300Block06656_06688.append screenA322300Block06688_06720

def screenA322300Rows06720_06784 : List CellEndpoint := screenA322300Rows06720_06752++screenA322300Rows06752_06784
theorem screenA322300Block06720_06784 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06720 screenA322300Boundary06784 screenA322300Rows06720_06784 :=
  screenA322300Block06720_06752.append screenA322300Block06752_06784

def screenA322300Rows06656_06784 : List CellEndpoint := screenA322300Rows06656_06720++screenA322300Rows06720_06784
theorem screenA322300Block06656_06784 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06656 screenA322300Boundary06784 screenA322300Rows06656_06784 :=
  screenA322300Block06656_06720.append screenA322300Block06720_06784

def screenA322300Rows06784_06848 : List CellEndpoint := screenA322300Rows06784_06816++screenA322300Rows06816_06848
theorem screenA322300Block06784_06848 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06784 screenA322300Boundary06848 screenA322300Rows06784_06848 :=
  screenA322300Block06784_06816.append screenA322300Block06816_06848

def screenA322300Rows06848_06912 : List CellEndpoint := screenA322300Rows06848_06880++screenA322300Rows06880_06912
theorem screenA322300Block06848_06912 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06848 screenA322300Boundary06912 screenA322300Rows06848_06912 :=
  screenA322300Block06848_06880.append screenA322300Block06880_06912

def screenA322300Rows06784_06912 : List CellEndpoint := screenA322300Rows06784_06848++screenA322300Rows06848_06912
theorem screenA322300Block06784_06912 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06784 screenA322300Boundary06912 screenA322300Rows06784_06912 :=
  screenA322300Block06784_06848.append screenA322300Block06848_06912

def screenA322300Rows06656_06912 : List CellEndpoint := screenA322300Rows06656_06784++screenA322300Rows06784_06912
theorem screenA322300Block06656_06912 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06656 screenA322300Boundary06912 screenA322300Rows06656_06912 :=
  screenA322300Block06656_06784.append screenA322300Block06784_06912

def screenA322300Rows06912_06976 : List CellEndpoint := screenA322300Rows06912_06944++screenA322300Rows06944_06976
theorem screenA322300Block06912_06976 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06912 screenA322300Boundary06976 screenA322300Rows06912_06976 :=
  screenA322300Block06912_06944.append screenA322300Block06944_06976

def screenA322300Rows06976_07040 : List CellEndpoint := screenA322300Rows06976_07008++screenA322300Rows07008_07040
theorem screenA322300Block06976_07040 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06976 screenA322300Boundary07040 screenA322300Rows06976_07040 :=
  screenA322300Block06976_07008.append screenA322300Block07008_07040

def screenA322300Rows06912_07040 : List CellEndpoint := screenA322300Rows06912_06976++screenA322300Rows06976_07040
theorem screenA322300Block06912_07040 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06912 screenA322300Boundary07040 screenA322300Rows06912_07040 :=
  screenA322300Block06912_06976.append screenA322300Block06976_07040

def screenA322300Rows07040_07104 : List CellEndpoint := screenA322300Rows07040_07072++screenA322300Rows07072_07104
theorem screenA322300Block07040_07104 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07040 screenA322300Boundary07104 screenA322300Rows07040_07104 :=
  screenA322300Block07040_07072.append screenA322300Block07072_07104

def screenA322300Rows07104_07168 : List CellEndpoint := screenA322300Rows07104_07136++screenA322300Rows07136_07168
theorem screenA322300Block07104_07168 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07104 screenA322300Boundary07168 screenA322300Rows07104_07168 :=
  screenA322300Block07104_07136.append screenA322300Block07136_07168

def screenA322300Rows07040_07168 : List CellEndpoint := screenA322300Rows07040_07104++screenA322300Rows07104_07168
theorem screenA322300Block07040_07168 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07040 screenA322300Boundary07168 screenA322300Rows07040_07168 :=
  screenA322300Block07040_07104.append screenA322300Block07104_07168

def screenA322300Rows06912_07168 : List CellEndpoint := screenA322300Rows06912_07040++screenA322300Rows07040_07168
theorem screenA322300Block06912_07168 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06912 screenA322300Boundary07168 screenA322300Rows06912_07168 :=
  screenA322300Block06912_07040.append screenA322300Block07040_07168

def screenA322300Rows06656_07168 : List CellEndpoint := screenA322300Rows06656_06912++screenA322300Rows06912_07168
theorem screenA322300Block06656_07168 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06656 screenA322300Boundary07168 screenA322300Rows06656_07168 :=
  screenA322300Block06656_06912.append screenA322300Block06912_07168

end V8.RealModel.ScreenGrid
