import V8Math.ScreenA102700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA102700Rows03072_03104 : List CellEndpoint := [
  ⟨3889071,4148130⟩,
  ⟨3888913,4147981⟩,
  ⟨3888755,4147832⟩,
  ⟨3888597,4147683⟩,
  ⟨3888440,4147534⟩,
  ⟨3888282,4147385⟩,
  ⟨3888124,4147236⟩,
  ⟨3887966,4147087⟩,
  ⟨3887809,4146939⟩,
  ⟨3887651,4146790⟩,
  ⟨3887494,4146641⟩,
  ⟨3887336,4146493⟩,
  ⟨3887179,4146344⟩,
  ⟨3887021,4146195⟩,
  ⟨3886864,4146047⟩,
  ⟨3886707,4145898⟩,
  ⟨3886549,4145750⟩,
  ⟨3886392,4145602⟩,
  ⟨3886235,4145453⟩,
  ⟨3886078,4145305⟩,
  ⟨3885921,4145157⟩,
  ⟨3885764,4145009⟩,
  ⟨3885607,4144861⟩,
  ⟨3885450,4144712⟩,
  ⟨3885293,4144564⟩,
  ⟨3885136,4144416⟩,
  ⟨3884979,4144268⟩,
  ⟨3884822,4144120⟩,
  ⟨3884666,4143973⟩,
  ⟨3884509,4143825⟩,
  ⟨3884352,4143677⟩,
  ⟨3884196,4143529⟩
]

theorem screenA102700Block03072_03104 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03072 screenA102700Boundary03104 screenA102700Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 3072 screenA102700Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows03104_03136 : List CellEndpoint := [
  ⟨3884039,4143381⟩,
  ⟨3883883,4143234⟩,
  ⟨3883726,4143086⟩,
  ⟨3883570,4142939⟩,
  ⟨3883413,4142791⟩,
  ⟨3883257,4142643⟩,
  ⟨3883101,4142496⟩,
  ⟨3882945,4142349⟩,
  ⟨3882788,4142201⟩,
  ⟨3882632,4142054⟩,
  ⟨3882476,4141907⟩,
  ⟨3882320,4141759⟩,
  ⟨3882164,4141612⟩,
  ⟨3882008,4141465⟩,
  ⟨3881852,4141318⟩,
  ⟨3881696,4141171⟩,
  ⟨3881540,4141024⟩,
  ⟨3881385,4140877⟩,
  ⟨3881229,4140730⟩,
  ⟨3881073,4140583⟩,
  ⟨3880918,4140436⟩,
  ⟨3880762,4140289⟩,
  ⟨3880606,4140142⟩,
  ⟨3880451,4139996⟩,
  ⟨3880295,4139849⟩,
  ⟨3880140,4139702⟩,
  ⟨3879985,4139556⟩,
  ⟨3879829,4139409⟩,
  ⟨3879674,4139263⟩,
  ⟨3879519,4139116⟩,
  ⟨3879363,4138970⟩,
  ⟨3879208,4138823⟩
]

theorem screenA102700Block03104_03136 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03104 screenA102700Boundary03136 screenA102700Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 3104 screenA102700Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows03136_03168 : List CellEndpoint := [
  ⟨3879053,4138677⟩,
  ⟨3878898,4138531⟩,
  ⟨3878743,4138384⟩,
  ⟨3878588,4138238⟩,
  ⟨3878433,4138092⟩,
  ⟨3878278,4137946⟩,
  ⟨3878123,4137800⟩,
  ⟨3877968,4137653⟩,
  ⟨3877814,4137507⟩,
  ⟨3877659,4137361⟩,
  ⟨3877504,4137216⟩,
  ⟨3877349,4137070⟩,
  ⟨3877195,4136924⟩,
  ⟨3877040,4136778⟩,
  ⟨3876886,4136632⟩,
  ⟨3876731,4136486⟩,
  ⟨3876577,4136341⟩,
  ⟨3876422,4136195⟩,
  ⟨3876268,4136049⟩,
  ⟨3876114,4135904⟩,
  ⟨3875960,4135758⟩,
  ⟨3875805,4135613⟩,
  ⟨3875651,4135467⟩,
  ⟨3875497,4135322⟩,
  ⟨3875343,4135177⟩,
  ⟨3875189,4135031⟩,
  ⟨3875035,4134886⟩,
  ⟨3874881,4134741⟩,
  ⟨3874727,4134596⟩,
  ⟨3874573,4134450⟩,
  ⟨3874419,4134305⟩,
  ⟨3874266,4134160⟩
]

theorem screenA102700Block03136_03168 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03136 screenA102700Boundary03168 screenA102700Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 3136 screenA102700Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows03168_03200 : List CellEndpoint := [
  ⟨3874112,4134015⟩,
  ⟨3873958,4133870⟩,
  ⟨3873804,4133725⟩,
  ⟨3873651,4133580⟩,
  ⟨3873497,4133436⟩,
  ⟨3873344,4133291⟩,
  ⟨3873190,4133146⟩,
  ⟨3873037,4133001⟩,
  ⟨3872883,4132856⟩,
  ⟨3872730,4132712⟩,
  ⟨3872577,4132567⟩,
  ⟨3872423,4132423⟩,
  ⟨3872270,4132278⟩,
  ⟨3872117,4132134⟩,
  ⟨3871964,4131989⟩,
  ⟨3871811,4131845⟩,
  ⟨3871658,4131700⟩,
  ⟨3871505,4131556⟩,
  ⟨3871352,4131412⟩,
  ⟨3871199,4131267⟩,
  ⟨3871046,4131123⟩,
  ⟨3870893,4130979⟩,
  ⟨3870740,4130835⟩,
  ⟨3870588,4130691⟩,
  ⟨3870435,4130547⟩,
  ⟨3870282,4130403⟩,
  ⟨3870130,4130259⟩,
  ⟨3869977,4130115⟩,
  ⟨3869824,4129971⟩,
  ⟨3869672,4129827⟩,
  ⟨3869519,4129683⟩,
  ⟨3869367,4129540⟩
]

theorem screenA102700Block03168_03200 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03168 screenA102700Boundary03200 screenA102700Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 3168 screenA102700Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows03200_03232 : List CellEndpoint := [
  ⟨3869215,4129396⟩,
  ⟨3869062,4129252⟩,
  ⟨3868910,4129108⟩,
  ⟨3868758,4128965⟩,
  ⟨3868606,4128821⟩,
  ⟨3868453,4128678⟩,
  ⟨3868301,4128534⟩,
  ⟨3868149,4128391⟩,
  ⟨3867997,4128247⟩,
  ⟨3867845,4128104⟩,
  ⟨3867693,4127961⟩,
  ⟨3867541,4127817⟩,
  ⟨3867389,4127674⟩,
  ⟨3867238,4127531⟩,
  ⟨3867086,4127388⟩,
  ⟨3866934,4127245⟩,
  ⟨3866782,4127102⟩,
  ⟨3866631,4126959⟩,
  ⟨3866479,4126816⟩,
  ⟨3866327,4126673⟩,
  ⟨3866176,4126530⟩,
  ⟨3866024,4126387⟩,
  ⟨3865873,4126244⟩,
  ⟨3865722,4126101⟩,
  ⟨3865570,4125958⟩,
  ⟨3865419,4125816⟩,
  ⟨3865268,4125673⟩,
  ⟨3865116,4125530⟩,
  ⟨3864965,4125388⟩,
  ⟨3864814,4125245⟩,
  ⟨3864663,4125103⟩,
  ⟨3864512,4124960⟩
]

theorem screenA102700Block03200_03232 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03200 screenA102700Boundary03232 screenA102700Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 3200 screenA102700Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows03232_03264 : List CellEndpoint := [
  ⟨3864361,4124818⟩,
  ⟨3864210,4124675⟩,
  ⟨3864059,4124533⟩,
  ⟨3863908,4124391⟩,
  ⟨3863757,4124248⟩,
  ⟨3863606,4124106⟩,
  ⟨3863455,4123964⟩,
  ⟨3863305,4123822⟩,
  ⟨3863154,4123680⟩,
  ⟨3863003,4123537⟩,
  ⟨3862853,4123395⟩,
  ⟨3862702,4123253⟩,
  ⟨3862551,4123111⟩,
  ⟨3862401,4122969⟩,
  ⟨3862250,4122828⟩,
  ⟨3862100,4122686⟩,
  ⟨3861950,4122544⟩,
  ⟨3861799,4122402⟩,
  ⟨3861649,4122260⟩,
  ⟨3861499,4122119⟩,
  ⟨3861348,4121977⟩,
  ⟨3861198,4121835⟩,
  ⟨3861048,4121694⟩,
  ⟨3860898,4121552⟩,
  ⟨3860748,4121411⟩,
  ⟨3860598,4121269⟩,
  ⟨3860448,4121128⟩,
  ⟨3860298,4120986⟩,
  ⟨3860148,4120845⟩,
  ⟨3859998,4120704⟩,
  ⟨3859849,4120563⟩,
  ⟨3859699,4120421⟩
]

theorem screenA102700Block03232_03264 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03232 screenA102700Boundary03264 screenA102700Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 3232 screenA102700Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows03264_03296 : List CellEndpoint := [
  ⟨3859549,4120280⟩,
  ⟨3859399,4120139⟩,
  ⟨3859250,4119998⟩,
  ⟨3859100,4119857⟩,
  ⟨3858951,4119716⟩,
  ⟨3858801,4119575⟩,
  ⟨3858652,4119434⟩,
  ⟨3858502,4119293⟩,
  ⟨3858353,4119152⟩,
  ⟨3858203,4119011⟩,
  ⟨3858054,4118870⟩,
  ⟨3857905,4118730⟩,
  ⟨3857755,4118589⟩,
  ⟨3857606,4118448⟩,
  ⟨3857457,4118308⟩,
  ⟨3857308,4118167⟩,
  ⟨3857159,4118026⟩,
  ⟨3857010,4117886⟩,
  ⟨3856861,4117745⟩,
  ⟨3856712,4117605⟩,
  ⟨3856563,4117464⟩,
  ⟨3856414,4117324⟩,
  ⟨3856265,4117184⟩,
  ⟨3856116,4117043⟩,
  ⟨3855968,4116903⟩,
  ⟨3855819,4116763⟩,
  ⟨3855670,4116623⟩,
  ⟨3855522,4116483⟩,
  ⟨3855373,4116342⟩,
  ⟨3855225,4116202⟩,
  ⟨3855076,4116062⟩,
  ⟨3854928,4115922⟩
]

theorem screenA102700Block03264_03296 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03264 screenA102700Boundary03296 screenA102700Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 3264 screenA102700Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows03296_03328 : List CellEndpoint := [
  ⟨3854779,4115782⟩,
  ⟨3854631,4115642⟩,
  ⟨3854482,4115503⟩,
  ⟨3854334,4115363⟩,
  ⟨3854186,4115223⟩,
  ⟨3854037,4115083⟩,
  ⟨3853889,4114943⟩,
  ⟨3853741,4114804⟩,
  ⟨3853593,4114664⟩,
  ⟨3853445,4114524⟩,
  ⟨3853297,4114385⟩,
  ⟨3853149,4114245⟩,
  ⟨3853001,4114106⟩,
  ⟨3852853,4113966⟩,
  ⟨3852705,4113827⟩,
  ⟨3852557,4113688⟩,
  ⟨3852409,4113548⟩,
  ⟨3852262,4113409⟩,
  ⟨3852114,4113270⟩,
  ⟨3851966,4113130⟩,
  ⟨3851819,4112991⟩,
  ⟨3851671,4112852⟩,
  ⟨3851523,4112713⟩,
  ⟨3851376,4112574⟩,
  ⟨3851228,4112435⟩,
  ⟨3851081,4112296⟩,
  ⟨3850934,4112157⟩,
  ⟨3850786,4112018⟩,
  ⟨3850639,4111879⟩,
  ⟨3850492,4111740⟩,
  ⟨3850344,4111601⟩,
  ⟨3850197,4111462⟩
]

theorem screenA102700Block03296_03328 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03296 screenA102700Boundary03328 screenA102700Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 3296 screenA102700Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows03328_03360 : List CellEndpoint := [
  ⟨3850050,4111324⟩,
  ⟨3849903,4111185⟩,
  ⟨3849756,4111046⟩,
  ⟨3849609,4110908⟩,
  ⟨3849462,4110769⟩,
  ⟨3849315,4110631⟩,
  ⟨3849168,4110492⟩,
  ⟨3849021,4110354⟩,
  ⟨3848874,4110215⟩,
  ⟨3848727,4110077⟩,
  ⟨3848580,4109938⟩,
  ⟨3848434,4109800⟩,
  ⟨3848287,4109662⟩,
  ⟨3848140,4109523⟩,
  ⟨3847994,4109385⟩,
  ⟨3847847,4109247⟩,
  ⟨3847700,4109109⟩,
  ⟨3847554,4108971⟩,
  ⟨3847407,4108833⟩,
  ⟨3847261,4108695⟩,
  ⟨3847115,4108557⟩,
  ⟨3846968,4108419⟩,
  ⟨3846822,4108281⟩,
  ⟨3846676,4108143⟩,
  ⟨3846529,4108005⟩,
  ⟨3846383,4107867⟩,
  ⟨3846237,4107729⟩,
  ⟨3846091,4107592⟩,
  ⟨3845945,4107454⟩,
  ⟨3845799,4107316⟩,
  ⟨3845653,4107179⟩,
  ⟨3845507,4107041⟩
]

theorem screenA102700Block03328_03360 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03328 screenA102700Boundary03360 screenA102700Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 3328 screenA102700Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows03360_03392 : List CellEndpoint := [
  ⟨3845361,4106903⟩,
  ⟨3845215,4106766⟩,
  ⟨3845069,4106628⟩,
  ⟨3844923,4106491⟩,
  ⟨3844778,4106353⟩,
  ⟨3844632,4106216⟩,
  ⟨3844486,4106079⟩,
  ⟨3844340,4105941⟩,
  ⟨3844195,4105804⟩,
  ⟨3844049,4105667⟩,
  ⟨3843904,4105530⟩,
  ⟨3843758,4105393⟩,
  ⟨3843613,4105255⟩,
  ⟨3843467,4105118⟩,
  ⟨3843322,4104981⟩,
  ⟨3843176,4104844⟩,
  ⟨3843031,4104707⟩,
  ⟨3842886,4104570⟩,
  ⟨3842741,4104434⟩,
  ⟨3842595,4104297⟩,
  ⟨3842450,4104160⟩,
  ⟨3842305,4104023⟩,
  ⟨3842160,4103886⟩,
  ⟨3842015,4103750⟩,
  ⟨3841870,4103613⟩,
  ⟨3841725,4103476⟩,
  ⟨3841580,4103340⟩,
  ⟨3841435,4103203⟩,
  ⟨3841290,4103066⟩,
  ⟨3841145,4102930⟩,
  ⟨3841001,4102793⟩,
  ⟨3840856,4102657⟩
]

theorem screenA102700Block03360_03392 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03360 screenA102700Boundary03392 screenA102700Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 3360 screenA102700Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows03392_03424 : List CellEndpoint := [
  ⟨3840711,4102521⟩,
  ⟨3840567,4102384⟩,
  ⟨3840422,4102248⟩,
  ⟨3840277,4102112⟩,
  ⟨3840133,4101975⟩,
  ⟨3839988,4101839⟩,
  ⟨3839844,4101703⟩,
  ⟨3839699,4101567⟩,
  ⟨3839555,4101431⟩,
  ⟨3839410,4101295⟩,
  ⟨3839266,4101159⟩,
  ⟨3839122,4101023⟩,
  ⟨3838978,4100887⟩,
  ⟨3838833,4100751⟩,
  ⟨3838689,4100615⟩,
  ⟨3838545,4100479⟩,
  ⟨3838401,4100343⟩,
  ⟨3838257,4100207⟩,
  ⟨3838113,4100072⟩,
  ⟨3837969,4099936⟩,
  ⟨3837825,4099800⟩,
  ⟨3837681,4099665⟩,
  ⟨3837537,4099529⟩,
  ⟨3837393,4099393⟩,
  ⟨3837249,4099258⟩,
  ⟨3837106,4099122⟩,
  ⟨3836962,4098987⟩,
  ⟨3836818,4098852⟩,
  ⟨3836674,4098716⟩,
  ⟨3836531,4098581⟩,
  ⟨3836387,4098445⟩,
  ⟨3836244,4098310⟩
]

theorem screenA102700Block03392_03424 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03392 screenA102700Boundary03424 screenA102700Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 3392 screenA102700Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows03424_03456 : List CellEndpoint := [
  ⟨3836100,4098175⟩,
  ⟨3835957,4098040⟩,
  ⟨3835813,4097905⟩,
  ⟨3835670,4097769⟩,
  ⟨3835526,4097634⟩,
  ⟨3835383,4097499⟩,
  ⟨3835240,4097364⟩,
  ⟨3835097,4097229⟩,
  ⟨3834953,4097094⟩,
  ⟨3834810,4096959⟩,
  ⟨3834667,4096824⟩,
  ⟨3834524,4096689⟩,
  ⟨3834381,4096555⟩,
  ⟨3834238,4096420⟩,
  ⟨3834095,4096285⟩,
  ⟨3833952,4096150⟩,
  ⟨3833809,4096016⟩,
  ⟨3833666,4095881⟩,
  ⟨3833523,4095746⟩,
  ⟨3833380,4095612⟩,
  ⟨3833238,4095477⟩,
  ⟨3833095,4095343⟩,
  ⟨3832952,4095208⟩,
  ⟨3832809,4095074⟩,
  ⟨3832667,4094939⟩,
  ⟨3832524,4094805⟩,
  ⟨3832382,4094671⟩,
  ⟨3832239,4094536⟩,
  ⟨3832097,4094402⟩,
  ⟨3831954,4094268⟩,
  ⟨3831812,4094134⟩,
  ⟨3831669,4094000⟩
]

theorem screenA102700Block03424_03456 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03424 screenA102700Boundary03456 screenA102700Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 3424 screenA102700Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows03456_03488 : List CellEndpoint := [
  ⟨3831527,4093865⟩,
  ⟨3831385,4093731⟩,
  ⟨3831242,4093597⟩,
  ⟨3831100,4093463⟩,
  ⟨3830958,4093329⟩,
  ⟨3830816,4093195⟩,
  ⟨3830674,4093061⟩,
  ⟨3830532,4092928⟩,
  ⟨3830390,4092794⟩,
  ⟨3830248,4092660⟩,
  ⟨3830106,4092526⟩,
  ⟨3829964,4092392⟩,
  ⟨3829822,4092259⟩,
  ⟨3829680,4092125⟩,
  ⟨3829538,4091991⟩,
  ⟨3829396,4091858⟩,
  ⟨3829254,4091724⟩,
  ⟨3829113,4091591⟩,
  ⟨3828971,4091457⟩,
  ⟨3828829,4091324⟩,
  ⟨3828688,4091190⟩,
  ⟨3828546,4091057⟩,
  ⟨3828405,4090923⟩,
  ⟨3828263,4090790⟩,
  ⟨3828122,4090657⟩,
  ⟨3827980,4090524⟩,
  ⟨3827839,4090390⟩,
  ⟨3827697,4090257⟩,
  ⟨3827556,4090124⟩,
  ⟨3827415,4089991⟩,
  ⟨3827274,4089858⟩,
  ⟨3827132,4089725⟩
]

theorem screenA102700Block03456_03488 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03456 screenA102700Boundary03488 screenA102700Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 3456 screenA102700Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows03488_03520 : List CellEndpoint := [
  ⟨3826991,4089592⟩,
  ⟨3826850,4089459⟩,
  ⟨3826709,4089326⟩,
  ⟨3826568,4089193⟩,
  ⟨3826427,4089060⟩,
  ⟨3826286,4088927⟩,
  ⟨3826145,4088794⟩,
  ⟨3826004,4088662⟩,
  ⟨3825863,4088529⟩,
  ⟨3825722,4088396⟩,
  ⟨3825581,4088263⟩,
  ⟨3825440,4088131⟩,
  ⟨3825300,4087998⟩,
  ⟨3825159,4087866⟩,
  ⟨3825018,4087733⟩,
  ⟨3824878,4087600⟩,
  ⟨3824737,4087468⟩,
  ⟨3824596,4087336⟩,
  ⟨3824456,4087203⟩,
  ⟨3824315,4087071⟩,
  ⟨3824175,4086938⟩,
  ⟨3824035,4086806⟩,
  ⟨3823894,4086674⟩,
  ⟨3823754,4086542⟩,
  ⟨3823613,4086409⟩,
  ⟨3823473,4086277⟩,
  ⟨3823333,4086145⟩,
  ⟨3823193,4086013⟩,
  ⟨3823052,4085881⟩,
  ⟨3822912,4085749⟩,
  ⟨3822772,4085617⟩,
  ⟨3822632,4085485⟩
]

theorem screenA102700Block03488_03520 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03488 screenA102700Boundary03520 screenA102700Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 3488 screenA102700Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows03520_03552 : List CellEndpoint := [
  ⟨3822492,4085353⟩,
  ⟨3822352,4085221⟩,
  ⟨3822212,4085089⟩,
  ⟨3822072,4084957⟩,
  ⟨3821932,4084826⟩,
  ⟨3821792,4084694⟩,
  ⟨3821652,4084562⟩,
  ⟨3821513,4084430⟩,
  ⟨3821373,4084299⟩,
  ⟨3821233,4084167⟩,
  ⟨3821093,4084035⟩,
  ⟨3820954,4083904⟩,
  ⟨3820814,4083772⟩,
  ⟨3820675,4083641⟩,
  ⟨3820535,4083509⟩,
  ⟨3820395,4083378⟩,
  ⟨3820256,4083247⟩,
  ⟨3820116,4083115⟩,
  ⟨3819977,4082984⟩,
  ⟨3819838,4082853⟩,
  ⟨3819698,4082721⟩,
  ⟨3819559,4082590⟩,
  ⟨3819420,4082459⟩,
  ⟨3819280,4082328⟩,
  ⟨3819141,4082197⟩,
  ⟨3819002,4082065⟩,
  ⟨3818863,4081934⟩,
  ⟨3818724,4081803⟩,
  ⟨3818585,4081672⟩,
  ⟨3818446,4081541⟩,
  ⟨3818307,4081410⟩,
  ⟨3818168,4081280⟩
]

theorem screenA102700Block03520_03552 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03520 screenA102700Boundary03552 screenA102700Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 3520 screenA102700Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows03552_03584 : List CellEndpoint := [
  ⟨3818029,4081149⟩,
  ⟨3817890,4081018⟩,
  ⟨3817751,4080887⟩,
  ⟨3817612,4080756⟩,
  ⟨3817473,4080626⟩,
  ⟨3817335,4080495⟩,
  ⟨3817196,4080364⟩,
  ⟨3817057,4080234⟩,
  ⟨3816919,4080103⟩,
  ⟨3816780,4079972⟩,
  ⟨3816641,4079842⟩,
  ⟨3816503,4079711⟩,
  ⟨3816364,4079581⟩,
  ⟨3816226,4079450⟩,
  ⟨3816087,4079320⟩,
  ⟨3815949,4079190⟩,
  ⟨3815811,4079059⟩,
  ⟨3815672,4078929⟩,
  ⟨3815534,4078799⟩,
  ⟨3815396,4078668⟩,
  ⟨3815257,4078538⟩,
  ⟨3815119,4078408⟩,
  ⟨3814981,4078278⟩,
  ⟨3814843,4078148⟩,
  ⟨3814705,4078018⟩,
  ⟨3814567,4077888⟩,
  ⟨3814429,4077758⟩,
  ⟨3814291,4077628⟩,
  ⟨3814153,4077498⟩,
  ⟨3814015,4077368⟩,
  ⟨3813877,4077238⟩,
  ⟨3813739,4077108⟩
]

theorem screenA102700Block03552_03584 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03552 screenA102700Boundary03584 screenA102700Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 3552 screenA102700Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows03072_03136 : List CellEndpoint := screenA102700Rows03072_03104++screenA102700Rows03104_03136
theorem screenA102700Block03072_03136 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03072 screenA102700Boundary03136 screenA102700Rows03072_03136 :=
  screenA102700Block03072_03104.append screenA102700Block03104_03136

def screenA102700Rows03136_03200 : List CellEndpoint := screenA102700Rows03136_03168++screenA102700Rows03168_03200
theorem screenA102700Block03136_03200 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03136 screenA102700Boundary03200 screenA102700Rows03136_03200 :=
  screenA102700Block03136_03168.append screenA102700Block03168_03200

def screenA102700Rows03072_03200 : List CellEndpoint := screenA102700Rows03072_03136++screenA102700Rows03136_03200
theorem screenA102700Block03072_03200 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03072 screenA102700Boundary03200 screenA102700Rows03072_03200 :=
  screenA102700Block03072_03136.append screenA102700Block03136_03200

def screenA102700Rows03200_03264 : List CellEndpoint := screenA102700Rows03200_03232++screenA102700Rows03232_03264
theorem screenA102700Block03200_03264 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03200 screenA102700Boundary03264 screenA102700Rows03200_03264 :=
  screenA102700Block03200_03232.append screenA102700Block03232_03264

def screenA102700Rows03264_03328 : List CellEndpoint := screenA102700Rows03264_03296++screenA102700Rows03296_03328
theorem screenA102700Block03264_03328 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03264 screenA102700Boundary03328 screenA102700Rows03264_03328 :=
  screenA102700Block03264_03296.append screenA102700Block03296_03328

def screenA102700Rows03200_03328 : List CellEndpoint := screenA102700Rows03200_03264++screenA102700Rows03264_03328
theorem screenA102700Block03200_03328 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03200 screenA102700Boundary03328 screenA102700Rows03200_03328 :=
  screenA102700Block03200_03264.append screenA102700Block03264_03328

def screenA102700Rows03072_03328 : List CellEndpoint := screenA102700Rows03072_03200++screenA102700Rows03200_03328
theorem screenA102700Block03072_03328 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03072 screenA102700Boundary03328 screenA102700Rows03072_03328 :=
  screenA102700Block03072_03200.append screenA102700Block03200_03328

def screenA102700Rows03328_03392 : List CellEndpoint := screenA102700Rows03328_03360++screenA102700Rows03360_03392
theorem screenA102700Block03328_03392 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03328 screenA102700Boundary03392 screenA102700Rows03328_03392 :=
  screenA102700Block03328_03360.append screenA102700Block03360_03392

def screenA102700Rows03392_03456 : List CellEndpoint := screenA102700Rows03392_03424++screenA102700Rows03424_03456
theorem screenA102700Block03392_03456 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03392 screenA102700Boundary03456 screenA102700Rows03392_03456 :=
  screenA102700Block03392_03424.append screenA102700Block03424_03456

def screenA102700Rows03328_03456 : List CellEndpoint := screenA102700Rows03328_03392++screenA102700Rows03392_03456
theorem screenA102700Block03328_03456 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03328 screenA102700Boundary03456 screenA102700Rows03328_03456 :=
  screenA102700Block03328_03392.append screenA102700Block03392_03456

def screenA102700Rows03456_03520 : List CellEndpoint := screenA102700Rows03456_03488++screenA102700Rows03488_03520
theorem screenA102700Block03456_03520 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03456 screenA102700Boundary03520 screenA102700Rows03456_03520 :=
  screenA102700Block03456_03488.append screenA102700Block03488_03520

def screenA102700Rows03520_03584 : List CellEndpoint := screenA102700Rows03520_03552++screenA102700Rows03552_03584
theorem screenA102700Block03520_03584 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03520 screenA102700Boundary03584 screenA102700Rows03520_03584 :=
  screenA102700Block03520_03552.append screenA102700Block03552_03584

def screenA102700Rows03456_03584 : List CellEndpoint := screenA102700Rows03456_03520++screenA102700Rows03520_03584
theorem screenA102700Block03456_03584 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03456 screenA102700Boundary03584 screenA102700Rows03456_03584 :=
  screenA102700Block03456_03520.append screenA102700Block03520_03584

def screenA102700Rows03328_03584 : List CellEndpoint := screenA102700Rows03328_03456++screenA102700Rows03456_03584
theorem screenA102700Block03328_03584 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03328 screenA102700Boundary03584 screenA102700Rows03328_03584 :=
  screenA102700Block03328_03456.append screenA102700Block03456_03584

def screenA102700Rows03072_03584 : List CellEndpoint := screenA102700Rows03072_03328++screenA102700Rows03328_03584
theorem screenA102700Block03072_03584 : GridCertificateBlock screenA102700Parameters screenA102700Boundary03072 screenA102700Boundary03584 screenA102700Rows03072_03584 :=
  screenA102700Block03072_03328.append screenA102700Block03328_03584

end V8.RealModel.ScreenGrid
