import V8Math.ScreenA104000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA104000Rows03072_03104 : List CellEndpoint := [
  ⟨3892243,4151122⟩,
  ⟨3892085,4150973⟩,
  ⟨3891927,4150824⟩,
  ⟨3891770,4150675⟩,
  ⟨3891612,4150527⟩,
  ⟨3891454,4150378⟩,
  ⟨3891297,4150229⟩,
  ⟨3891139,4150080⟩,
  ⟨3890982,4149932⟩,
  ⟨3890824,4149783⟩,
  ⟨3890667,4149635⟩,
  ⟨3890509,4149486⟩,
  ⟨3890352,4149338⟩,
  ⟨3890195,4149189⟩,
  ⟨3890037,4149041⟩,
  ⟨3889880,4148892⟩,
  ⟨3889723,4148744⟩,
  ⟨3889566,4148596⟩,
  ⟨3889409,4148448⟩,
  ⟨3889252,4148299⟩,
  ⟨3889095,4148151⟩,
  ⟨3888938,4148003⟩,
  ⟨3888781,4147855⟩,
  ⟨3888624,4147707⟩,
  ⟨3888467,4147559⟩,
  ⟨3888311,4147411⟩,
  ⟨3888154,4147263⟩,
  ⟨3887997,4147115⟩,
  ⟨3887841,4146968⟩,
  ⟨3887684,4146820⟩,
  ⟨3887528,4146672⟩,
  ⟨3887371,4146525⟩
]

theorem screenA104000Block03072_03104 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03072 screenA104000Boundary03104 screenA104000Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 3072 screenA104000Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows03104_03136 : List CellEndpoint := [
  ⟨3887215,4146377⟩,
  ⟨3887058,4146229⟩,
  ⟨3886902,4146082⟩,
  ⟨3886746,4145934⟩,
  ⟨3886589,4145787⟩,
  ⟨3886433,4145639⟩,
  ⟨3886277,4145492⟩,
  ⟨3886121,4145345⟩,
  ⟨3885965,4145197⟩,
  ⟨3885809,4145050⟩,
  ⟨3885653,4144903⟩,
  ⟨3885497,4144756⟩,
  ⟨3885341,4144609⟩,
  ⟨3885185,4144462⟩,
  ⟨3885029,4144315⟩,
  ⟨3884874,4144168⟩,
  ⟨3884718,4144021⟩,
  ⟨3884562,4143874⟩,
  ⟨3884406,4143727⟩,
  ⟨3884251,4143580⟩,
  ⟨3884095,4143433⟩,
  ⟨3883940,4143287⟩,
  ⟨3883784,4143140⟩,
  ⟨3883629,4142993⟩,
  ⟨3883474,4142847⟩,
  ⟨3883318,4142700⟩,
  ⟨3883163,4142554⟩,
  ⟨3883008,4142407⟩,
  ⟨3882853,4142261⟩,
  ⟨3882697,4142114⟩,
  ⟨3882542,4141968⟩,
  ⟨3882387,4141822⟩
]

theorem screenA104000Block03104_03136 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03104 screenA104000Boundary03136 screenA104000Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 3104 screenA104000Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows03136_03168 : List CellEndpoint := [
  ⟨3882232,4141675⟩,
  ⟨3882077,4141529⟩,
  ⟨3881922,4141383⟩,
  ⟨3881767,4141237⟩,
  ⟨3881613,4141091⟩,
  ⟨3881458,4140945⟩,
  ⟨3881303,4140799⟩,
  ⟨3881148,4140653⟩,
  ⟨3880994,4140507⟩,
  ⟨3880839,4140361⟩,
  ⟨3880684,4140215⟩,
  ⟨3880530,4140069⟩,
  ⟨3880375,4139923⟩,
  ⟨3880221,4139778⟩,
  ⟨3880067,4139632⟩,
  ⟨3879912,4139486⟩,
  ⟨3879758,4139341⟩,
  ⟨3879604,4139195⟩,
  ⟨3879449,4139050⟩,
  ⟨3879295,4138904⟩,
  ⟨3879141,4138759⟩,
  ⟨3878987,4138613⟩,
  ⟨3878833,4138468⟩,
  ⟨3878679,4138323⟩,
  ⟨3878525,4138178⟩,
  ⟨3878371,4138032⟩,
  ⟨3878217,4137887⟩,
  ⟨3878063,4137742⟩,
  ⟨3877909,4137597⟩,
  ⟨3877756,4137452⟩,
  ⟨3877602,4137307⟩,
  ⟨3877448,4137162⟩
]

theorem screenA104000Block03136_03168 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03136 screenA104000Boundary03168 screenA104000Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 3136 screenA104000Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows03168_03200 : List CellEndpoint := [
  ⟨3877295,4137017⟩,
  ⟨3877141,4136872⟩,
  ⟨3876987,4136727⟩,
  ⟨3876834,4136582⟩,
  ⟨3876681,4136438⟩,
  ⟨3876527,4136293⟩,
  ⟨3876374,4136148⟩,
  ⟨3876220,4136003⟩,
  ⟨3876067,4135859⟩,
  ⟨3875914,4135714⟩,
  ⟨3875761,4135570⟩,
  ⟨3875608,4135425⟩,
  ⟨3875454,4135281⟩,
  ⟨3875301,4135136⟩,
  ⟨3875148,4134992⟩,
  ⟨3874995,4134848⟩,
  ⟨3874842,4134703⟩,
  ⟨3874689,4134559⟩,
  ⟨3874537,4134415⟩,
  ⟨3874384,4134271⟩,
  ⟨3874231,4134127⟩,
  ⟨3874078,4133983⟩,
  ⟨3873926,4133839⟩,
  ⟨3873773,4133695⟩,
  ⟨3873620,4133551⟩,
  ⟨3873468,4133407⟩,
  ⟨3873315,4133263⟩,
  ⟨3873163,4133119⟩,
  ⟨3873010,4132975⟩,
  ⟨3872858,4132832⟩,
  ⟨3872706,4132688⟩,
  ⟨3872553,4132544⟩
]

theorem screenA104000Block03168_03200 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03168 screenA104000Boundary03200 screenA104000Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 3168 screenA104000Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows03200_03232 : List CellEndpoint := [
  ⟨3872401,4132400⟩,
  ⟨3872249,4132257⟩,
  ⟨3872097,4132113⟩,
  ⟨3871945,4131970⟩,
  ⟨3871792,4131826⟩,
  ⟨3871640,4131683⟩,
  ⟨3871488,4131540⟩,
  ⟨3871336,4131396⟩,
  ⟨3871184,4131253⟩,
  ⟨3871033,4131110⟩,
  ⟨3870881,4130966⟩,
  ⟨3870729,4130823⟩,
  ⟨3870577,4130680⟩,
  ⟨3870425,4130537⟩,
  ⟨3870274,4130394⟩,
  ⟨3870122,4130251⟩,
  ⟨3869971,4130108⟩,
  ⟨3869819,4129965⟩,
  ⟨3869667,4129822⟩,
  ⟨3869516,4129679⟩,
  ⟨3869365,4129536⟩,
  ⟨3869213,4129393⟩,
  ⟨3869062,4129251⟩,
  ⟨3868911,4129108⟩,
  ⟨3868759,4128965⟩,
  ⟨3868608,4128823⟩,
  ⟨3868457,4128680⟩,
  ⟨3868306,4128538⟩,
  ⟨3868155,4128395⟩,
  ⟨3868004,4128253⟩,
  ⟨3867853,4128110⟩,
  ⟨3867702,4127968⟩
]

theorem screenA104000Block03200_03232 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03200 screenA104000Boundary03232 screenA104000Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 3200 screenA104000Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows03232_03264 : List CellEndpoint := [
  ⟨3867551,4127825⟩,
  ⟨3867400,4127683⟩,
  ⟨3867249,4127541⟩,
  ⟨3867098,4127399⟩,
  ⟨3866947,4127256⟩,
  ⟨3866797,4127114⟩,
  ⟨3866646,4126972⟩,
  ⟨3866495,4126830⟩,
  ⟨3866345,4126688⟩,
  ⟨3866194,4126546⟩,
  ⟨3866044,4126404⟩,
  ⟨3865893,4126262⟩,
  ⟨3865743,4126120⟩,
  ⟨3865592,4125978⟩,
  ⟨3865442,4125837⟩,
  ⟨3865292,4125695⟩,
  ⟨3865141,4125553⟩,
  ⟨3864991,4125411⟩,
  ⟨3864841,4125270⟩,
  ⟨3864691,4125128⟩,
  ⟨3864541,4124987⟩,
  ⟨3864391,4124845⟩,
  ⟨3864241,4124704⟩,
  ⟨3864091,4124562⟩,
  ⟨3863941,4124421⟩,
  ⟨3863791,4124279⟩,
  ⟨3863641,4124138⟩,
  ⟨3863491,4123997⟩,
  ⟨3863341,4123855⟩,
  ⟨3863192,4123714⟩,
  ⟨3863042,4123573⟩,
  ⟨3862892,4123432⟩
]

theorem screenA104000Block03232_03264 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03232 screenA104000Boundary03264 screenA104000Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 3232 screenA104000Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows03264_03296 : List CellEndpoint := [
  ⟨3862743,4123291⟩,
  ⟨3862593,4123150⟩,
  ⟨3862444,4123009⟩,
  ⟨3862294,4122868⟩,
  ⟨3862145,4122727⟩,
  ⟨3861995,4122586⟩,
  ⟨3861846,4122445⟩,
  ⟨3861696,4122304⟩,
  ⟨3861547,4122163⟩,
  ⟨3861398,4122023⟩,
  ⟨3861249,4121882⟩,
  ⟨3861100,4121741⟩,
  ⟨3860950,4121601⟩,
  ⟨3860801,4121460⟩,
  ⟨3860652,4121320⟩,
  ⟨3860503,4121179⟩,
  ⟨3860354,4121039⟩,
  ⟨3860205,4120898⟩,
  ⟨3860056,4120758⟩,
  ⟨3859908,4120617⟩,
  ⟨3859759,4120477⟩,
  ⟨3859610,4120337⟩,
  ⟨3859461,4120196⟩,
  ⟨3859313,4120056⟩,
  ⟨3859164,4119916⟩,
  ⟨3859015,4119776⟩,
  ⟨3858867,4119636⟩,
  ⟨3858718,4119496⟩,
  ⟨3858570,4119356⟩,
  ⟨3858421,4119216⟩,
  ⟨3858273,4119076⟩,
  ⟨3858125,4118936⟩
]

theorem screenA104000Block03264_03296 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03264 screenA104000Boundary03296 screenA104000Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 3264 screenA104000Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows03296_03328 : List CellEndpoint := [
  ⟨3857976,4118796⟩,
  ⟨3857828,4118656⟩,
  ⟨3857680,4118516⟩,
  ⟨3857531,4118377⟩,
  ⟨3857383,4118237⟩,
  ⟨3857235,4118097⟩,
  ⟨3857087,4117958⟩,
  ⟨3856939,4117818⟩,
  ⟨3856791,4117679⟩,
  ⟨3856643,4117539⟩,
  ⟨3856495,4117400⟩,
  ⟨3856347,4117260⟩,
  ⟨3856199,4117121⟩,
  ⟨3856052,4116981⟩,
  ⟨3855904,4116842⟩,
  ⟨3855756,4116703⟩,
  ⟨3855608,4116563⟩,
  ⟨3855461,4116424⟩,
  ⟨3855313,4116285⟩,
  ⟨3855166,4116146⟩,
  ⟨3855018,4116007⟩,
  ⟨3854871,4115868⟩,
  ⟨3854723,4115729⟩,
  ⟨3854576,4115590⟩,
  ⟨3854428,4115451⟩,
  ⟨3854281,4115312⟩,
  ⟨3854134,4115173⟩,
  ⟨3853986,4115034⟩,
  ⟨3853839,4114895⟩,
  ⟨3853692,4114756⟩,
  ⟨3853545,4114618⟩,
  ⟨3853398,4114479⟩
]

theorem screenA104000Block03296_03328 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03296 screenA104000Boundary03328 screenA104000Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 3296 screenA104000Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows03328_03360 : List CellEndpoint := [
  ⟨3853251,4114340⟩,
  ⟨3853104,4114202⟩,
  ⟨3852957,4114063⟩,
  ⟨3852810,4113925⟩,
  ⟨3852663,4113786⟩,
  ⟨3852516,4113648⟩,
  ⟨3852369,4113509⟩,
  ⟨3852222,4113371⟩,
  ⟨3852076,4113232⟩,
  ⟨3851929,4113094⟩,
  ⟨3851782,4112956⟩,
  ⟨3851635,4112818⟩,
  ⟨3851489,4112679⟩,
  ⟨3851342,4112541⟩,
  ⟨3851196,4112403⟩,
  ⟨3851049,4112265⟩,
  ⟨3850903,4112127⟩,
  ⟨3850756,4111989⟩,
  ⟨3850610,4111851⟩,
  ⟨3850464,4111713⟩,
  ⟨3850318,4111575⟩,
  ⟨3850171,4111437⟩,
  ⟨3850025,4111299⟩,
  ⟨3849879,4111162⟩,
  ⟨3849733,4111024⟩,
  ⟨3849587,4110886⟩,
  ⟨3849441,4110748⟩,
  ⟨3849295,4110611⟩,
  ⟨3849149,4110473⟩,
  ⟨3849003,4110335⟩,
  ⟨3848857,4110198⟩,
  ⟨3848711,4110060⟩
]

theorem screenA104000Block03328_03360 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03328 screenA104000Boundary03360 screenA104000Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 3328 screenA104000Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows03360_03392 : List CellEndpoint := [
  ⟨3848565,4109923⟩,
  ⟨3848419,4109786⟩,
  ⟨3848274,4109648⟩,
  ⟨3848128,4109511⟩,
  ⟨3847982,4109373⟩,
  ⟨3847837,4109236⟩,
  ⟨3847691,4109099⟩,
  ⟨3847545,4108962⟩,
  ⟨3847400,4108825⟩,
  ⟨3847254,4108687⟩,
  ⟨3847109,4108550⟩,
  ⟨3846964,4108413⟩,
  ⟨3846818,4108276⟩,
  ⟨3846673,4108139⟩,
  ⟨3846528,4108002⟩,
  ⟨3846382,4107865⟩,
  ⟨3846237,4107728⟩,
  ⟨3846092,4107592⟩,
  ⟨3845947,4107455⟩,
  ⟨3845802,4107318⟩,
  ⟨3845657,4107181⟩,
  ⟨3845512,4107045⟩,
  ⟨3845367,4106908⟩,
  ⟨3845222,4106771⟩,
  ⟨3845077,4106635⟩,
  ⟨3844932,4106498⟩,
  ⟨3844787,4106362⟩,
  ⟨3844642,4106225⟩,
  ⟨3844498,4106089⟩,
  ⟨3844353,4105952⟩,
  ⟨3844208,4105816⟩,
  ⟨3844063,4105680⟩
]

theorem screenA104000Block03360_03392 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03360 screenA104000Boundary03392 screenA104000Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 3360 screenA104000Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows03392_03424 : List CellEndpoint := [
  ⟨3843919,4105543⟩,
  ⟨3843774,4105407⟩,
  ⟨3843630,4105271⟩,
  ⟨3843485,4105134⟩,
  ⟨3843341,4104998⟩,
  ⟨3843196,4104862⟩,
  ⟨3843052,4104726⟩,
  ⟨3842908,4104590⟩,
  ⟨3842763,4104454⟩,
  ⟨3842619,4104318⟩,
  ⟨3842475,4104182⟩,
  ⟨3842331,4104046⟩,
  ⟨3842187,4103910⟩,
  ⟨3842042,4103775⟩,
  ⟨3841898,4103639⟩,
  ⟨3841754,4103503⟩,
  ⟨3841610,4103367⟩,
  ⟨3841466,4103232⟩,
  ⟨3841322,4103096⟩,
  ⟨3841178,4102960⟩,
  ⟨3841035,4102825⟩,
  ⟨3840891,4102689⟩,
  ⟨3840747,4102554⟩,
  ⟨3840603,4102418⟩,
  ⟨3840460,4102283⟩,
  ⟨3840316,4102147⟩,
  ⟨3840172,4102012⟩,
  ⟨3840029,4101877⟩,
  ⟨3839885,4101741⟩,
  ⟨3839742,4101606⟩,
  ⟨3839598,4101471⟩,
  ⟨3839455,4101336⟩
]

theorem screenA104000Block03392_03424 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03392 screenA104000Boundary03424 screenA104000Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 3392 screenA104000Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows03424_03456 : List CellEndpoint := [
  ⟨3839311,4101200⟩,
  ⟨3839168,4101065⟩,
  ⟨3839025,4100930⟩,
  ⟨3838881,4100795⟩,
  ⟨3838738,4100660⟩,
  ⟨3838595,4100525⟩,
  ⟨3838452,4100390⟩,
  ⟨3838308,4100255⟩,
  ⟨3838165,4100120⟩,
  ⟨3838022,4099986⟩,
  ⟨3837879,4099851⟩,
  ⟨3837736,4099716⟩,
  ⟨3837593,4099581⟩,
  ⟨3837450,4099446⟩,
  ⟨3837307,4099312⟩,
  ⟨3837165,4099177⟩,
  ⟨3837022,4099043⟩,
  ⟨3836879,4098908⟩,
  ⟨3836736,4098774⟩,
  ⟨3836593,4098639⟩,
  ⟨3836451,4098505⟩,
  ⟨3836308,4098370⟩,
  ⟨3836166,4098236⟩,
  ⟨3836023,4098101⟩,
  ⟨3835880,4097967⟩,
  ⟨3835738,4097833⟩,
  ⟨3835596,4097699⟩,
  ⟨3835453,4097564⟩,
  ⟨3835311,4097430⟩,
  ⟨3835168,4097296⟩,
  ⟨3835026,4097162⟩,
  ⟨3834884,4097028⟩
]

theorem screenA104000Block03424_03456 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03424 screenA104000Boundary03456 screenA104000Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 3424 screenA104000Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows03456_03488 : List CellEndpoint := [
  ⟨3834742,4096894⟩,
  ⟨3834599,4096760⟩,
  ⟨3834457,4096626⟩,
  ⟨3834315,4096492⟩,
  ⟨3834173,4096358⟩,
  ⟨3834031,4096224⟩,
  ⟨3833889,4096090⟩,
  ⟨3833747,4095957⟩,
  ⟨3833605,4095823⟩,
  ⟨3833463,4095689⟩,
  ⟨3833321,4095555⟩,
  ⟨3833179,4095422⟩,
  ⟨3833038,4095288⟩,
  ⟨3832896,4095154⟩,
  ⟨3832754,4095021⟩,
  ⟨3832612,4094887⟩,
  ⟨3832471,4094754⟩,
  ⟨3832329,4094620⟩,
  ⟨3832188,4094487⟩,
  ⟨3832046,4094354⟩,
  ⟨3831905,4094220⟩,
  ⟨3831763,4094087⟩,
  ⟨3831622,4093954⟩,
  ⟨3831480,4093821⟩,
  ⟨3831339,4093687⟩,
  ⟨3831198,4093554⟩,
  ⟨3831056,4093421⟩,
  ⟨3830915,4093288⟩,
  ⟨3830774,4093155⟩,
  ⟨3830633,4093022⟩,
  ⟨3830491,4092889⟩,
  ⟨3830350,4092756⟩
]

theorem screenA104000Block03456_03488 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03456 screenA104000Boundary03488 screenA104000Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 3456 screenA104000Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows03488_03520 : List CellEndpoint := [
  ⟨3830209,4092623⟩,
  ⟨3830068,4092490⟩,
  ⟨3829927,4092357⟩,
  ⟨3829786,4092224⟩,
  ⟨3829645,4092092⟩,
  ⟨3829504,4091959⟩,
  ⟨3829363,4091826⟩,
  ⟨3829223,4091693⟩,
  ⟨3829082,4091561⟩,
  ⟨3828941,4091428⟩,
  ⟨3828800,4091295⟩,
  ⟨3828660,4091163⟩,
  ⟨3828519,4091030⟩,
  ⟨3828378,4090898⟩,
  ⟨3828238,4090765⟩,
  ⟨3828097,4090633⟩,
  ⟨3827957,4090501⟩,
  ⟨3827816,4090368⟩,
  ⟨3827676,4090236⟩,
  ⟨3827535,4090104⟩,
  ⟨3827395,4089971⟩,
  ⟨3827255,4089839⟩,
  ⟨3827114,4089707⟩,
  ⟨3826974,4089575⟩,
  ⟨3826834,4089443⟩,
  ⟨3826694,4089311⟩,
  ⟨3826554,4089179⟩,
  ⟨3826414,4089047⟩,
  ⟨3826273,4088915⟩,
  ⟨3826133,4088783⟩,
  ⟨3825993,4088651⟩,
  ⟨3825853,4088519⟩
]

theorem screenA104000Block03488_03520 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03488 screenA104000Boundary03520 screenA104000Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 3488 screenA104000Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows03520_03552 : List CellEndpoint := [
  ⟨3825713,4088387⟩,
  ⟨3825574,4088255⟩,
  ⟨3825434,4088123⟩,
  ⟨3825294,4087992⟩,
  ⟨3825154,4087860⟩,
  ⟨3825014,4087728⟩,
  ⟨3824875,4087597⟩,
  ⟨3824735,4087465⟩,
  ⟨3824595,4087333⟩,
  ⟨3824456,4087202⟩,
  ⟨3824316,4087070⟩,
  ⟨3824176,4086939⟩,
  ⟨3824037,4086807⟩,
  ⟨3823897,4086676⟩,
  ⟨3823758,4086545⟩,
  ⟨3823618,4086413⟩,
  ⟨3823479,4086282⟩,
  ⟨3823340,4086151⟩,
  ⟨3823200,4086019⟩,
  ⟨3823061,4085888⟩,
  ⟨3822922,4085757⟩,
  ⟨3822783,4085626⟩,
  ⟨3822643,4085495⟩,
  ⟨3822504,4085364⟩,
  ⟨3822365,4085233⟩,
  ⟨3822226,4085102⟩,
  ⟨3822087,4084971⟩,
  ⟨3821948,4084840⟩,
  ⟨3821809,4084709⟩,
  ⟨3821670,4084578⟩,
  ⟨3821531,4084447⟩,
  ⟨3821392,4084316⟩
]

theorem screenA104000Block03520_03552 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03520 screenA104000Boundary03552 screenA104000Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 3520 screenA104000Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows03552_03584 : List CellEndpoint := [
  ⟨3821254,4084186⟩,
  ⟨3821115,4084055⟩,
  ⟨3820976,4083924⟩,
  ⟨3820837,4083793⟩,
  ⟨3820699,4083663⟩,
  ⟨3820560,4083532⟩,
  ⟨3820421,4083402⟩,
  ⟨3820283,4083271⟩,
  ⟨3820144,4083140⟩,
  ⟨3820006,4083010⟩,
  ⟨3819867,4082880⟩,
  ⟨3819729,4082749⟩,
  ⟨3819590,4082619⟩,
  ⟨3819452,4082488⟩,
  ⟨3819314,4082358⟩,
  ⟨3819175,4082228⟩,
  ⟨3819037,4082098⟩,
  ⟨3818899,4081967⟩,
  ⟨3818761,4081837⟩,
  ⟨3818622,4081707⟩,
  ⟨3818484,4081577⟩,
  ⟨3818346,4081447⟩,
  ⟨3818208,4081317⟩,
  ⟨3818070,4081187⟩,
  ⟨3817932,4081057⟩,
  ⟨3817794,4080927⟩,
  ⟨3817656,4080797⟩,
  ⟨3817518,4080667⟩,
  ⟨3817380,4080537⟩,
  ⟨3817242,4080407⟩,
  ⟨3817105,4080277⟩,
  ⟨3816967,4080148⟩
]

theorem screenA104000Block03552_03584 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03552 screenA104000Boundary03584 screenA104000Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 3552 screenA104000Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows03072_03136 : List CellEndpoint := screenA104000Rows03072_03104++screenA104000Rows03104_03136
theorem screenA104000Block03072_03136 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03072 screenA104000Boundary03136 screenA104000Rows03072_03136 :=
  screenA104000Block03072_03104.append screenA104000Block03104_03136

def screenA104000Rows03136_03200 : List CellEndpoint := screenA104000Rows03136_03168++screenA104000Rows03168_03200
theorem screenA104000Block03136_03200 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03136 screenA104000Boundary03200 screenA104000Rows03136_03200 :=
  screenA104000Block03136_03168.append screenA104000Block03168_03200

def screenA104000Rows03072_03200 : List CellEndpoint := screenA104000Rows03072_03136++screenA104000Rows03136_03200
theorem screenA104000Block03072_03200 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03072 screenA104000Boundary03200 screenA104000Rows03072_03200 :=
  screenA104000Block03072_03136.append screenA104000Block03136_03200

def screenA104000Rows03200_03264 : List CellEndpoint := screenA104000Rows03200_03232++screenA104000Rows03232_03264
theorem screenA104000Block03200_03264 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03200 screenA104000Boundary03264 screenA104000Rows03200_03264 :=
  screenA104000Block03200_03232.append screenA104000Block03232_03264

def screenA104000Rows03264_03328 : List CellEndpoint := screenA104000Rows03264_03296++screenA104000Rows03296_03328
theorem screenA104000Block03264_03328 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03264 screenA104000Boundary03328 screenA104000Rows03264_03328 :=
  screenA104000Block03264_03296.append screenA104000Block03296_03328

def screenA104000Rows03200_03328 : List CellEndpoint := screenA104000Rows03200_03264++screenA104000Rows03264_03328
theorem screenA104000Block03200_03328 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03200 screenA104000Boundary03328 screenA104000Rows03200_03328 :=
  screenA104000Block03200_03264.append screenA104000Block03264_03328

def screenA104000Rows03072_03328 : List CellEndpoint := screenA104000Rows03072_03200++screenA104000Rows03200_03328
theorem screenA104000Block03072_03328 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03072 screenA104000Boundary03328 screenA104000Rows03072_03328 :=
  screenA104000Block03072_03200.append screenA104000Block03200_03328

def screenA104000Rows03328_03392 : List CellEndpoint := screenA104000Rows03328_03360++screenA104000Rows03360_03392
theorem screenA104000Block03328_03392 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03328 screenA104000Boundary03392 screenA104000Rows03328_03392 :=
  screenA104000Block03328_03360.append screenA104000Block03360_03392

def screenA104000Rows03392_03456 : List CellEndpoint := screenA104000Rows03392_03424++screenA104000Rows03424_03456
theorem screenA104000Block03392_03456 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03392 screenA104000Boundary03456 screenA104000Rows03392_03456 :=
  screenA104000Block03392_03424.append screenA104000Block03424_03456

def screenA104000Rows03328_03456 : List CellEndpoint := screenA104000Rows03328_03392++screenA104000Rows03392_03456
theorem screenA104000Block03328_03456 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03328 screenA104000Boundary03456 screenA104000Rows03328_03456 :=
  screenA104000Block03328_03392.append screenA104000Block03392_03456

def screenA104000Rows03456_03520 : List CellEndpoint := screenA104000Rows03456_03488++screenA104000Rows03488_03520
theorem screenA104000Block03456_03520 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03456 screenA104000Boundary03520 screenA104000Rows03456_03520 :=
  screenA104000Block03456_03488.append screenA104000Block03488_03520

def screenA104000Rows03520_03584 : List CellEndpoint := screenA104000Rows03520_03552++screenA104000Rows03552_03584
theorem screenA104000Block03520_03584 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03520 screenA104000Boundary03584 screenA104000Rows03520_03584 :=
  screenA104000Block03520_03552.append screenA104000Block03552_03584

def screenA104000Rows03456_03584 : List CellEndpoint := screenA104000Rows03456_03520++screenA104000Rows03520_03584
theorem screenA104000Block03456_03584 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03456 screenA104000Boundary03584 screenA104000Rows03456_03584 :=
  screenA104000Block03456_03520.append screenA104000Block03520_03584

def screenA104000Rows03328_03584 : List CellEndpoint := screenA104000Rows03328_03456++screenA104000Rows03456_03584
theorem screenA104000Block03328_03584 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03328 screenA104000Boundary03584 screenA104000Rows03328_03584 :=
  screenA104000Block03328_03456.append screenA104000Block03456_03584

def screenA104000Rows03072_03584 : List CellEndpoint := screenA104000Rows03072_03328++screenA104000Rows03328_03584
theorem screenA104000Block03072_03584 : GridCertificateBlock screenA104000Parameters screenA104000Boundary03072 screenA104000Boundary03584 screenA104000Rows03072_03584 :=
  screenA104000Block03072_03328.append screenA104000Block03328_03584

end V8.RealModel.ScreenGrid
