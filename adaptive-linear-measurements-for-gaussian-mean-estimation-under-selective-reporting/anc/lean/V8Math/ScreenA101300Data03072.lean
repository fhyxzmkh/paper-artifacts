import V8Math.ScreenA101300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA101300Rows03072_03104 : List CellEndpoint := [
  ⟨3885855,4145096⟩,
  ⟨3885697,4144947⟩,
  ⟨3885539,4144798⟩,
  ⟨3885381,4144648⟩,
  ⟨3885223,4144499⟩,
  ⟨3885065,4144350⟩,
  ⟨3884907,4144201⟩,
  ⟨3884749,4144053⟩,
  ⟨3884592,4143904⟩,
  ⟨3884434,4143755⟩,
  ⟨3884276,4143606⟩,
  ⟨3884119,4143457⟩,
  ⟨3883961,4143309⟩,
  ⟨3883804,4143160⟩,
  ⟨3883646,4143012⟩,
  ⟨3883489,4142863⟩,
  ⟨3883331,4142714⟩,
  ⟨3883174,4142566⟩,
  ⟨3883017,4142418⟩,
  ⟨3882859,4142269⟩,
  ⟨3882702,4142121⟩,
  ⟨3882545,4141973⟩,
  ⟨3882388,4141824⟩,
  ⟨3882231,4141676⟩,
  ⟨3882074,4141528⟩,
  ⟨3881917,4141380⟩,
  ⟨3881760,4141232⟩,
  ⟨3881603,4141084⟩,
  ⟨3881446,4140936⟩,
  ⟨3881289,4140788⟩,
  ⟨3881133,4140640⟩,
  ⟨3880976,4140492⟩
]

theorem screenA101300Block03072_03104 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03072 screenA101300Boundary03104 screenA101300Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 3072 screenA101300Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows03104_03136 : List CellEndpoint := [
  ⟨3880819,4140344⟩,
  ⟨3880663,4140196⟩,
  ⟨3880506,4140049⟩,
  ⟨3880350,4139901⟩,
  ⟨3880193,4139753⟩,
  ⟨3880037,4139606⟩,
  ⟨3879880,4139458⟩,
  ⟨3879724,4139311⟩,
  ⟨3879568,4139163⟩,
  ⟨3879411,4139016⟩,
  ⟨3879255,4138868⟩,
  ⟨3879099,4138721⟩,
  ⟨3878943,4138574⟩,
  ⟨3878787,4138426⟩,
  ⟨3878631,4138279⟩,
  ⟨3878475,4138132⟩,
  ⟨3878319,4137985⟩,
  ⟨3878163,4137838⟩,
  ⟨3878007,4137691⟩,
  ⟨3877851,4137544⟩,
  ⟨3877695,4137397⟩,
  ⟨3877540,4137250⟩,
  ⟨3877384,4137103⟩,
  ⟨3877228,4136956⟩,
  ⟨3877073,4136809⟩,
  ⟨3876917,4136663⟩,
  ⟨3876762,4136516⟩,
  ⟨3876606,4136369⟩,
  ⟨3876451,4136223⟩,
  ⟨3876295,4136076⟩,
  ⟨3876140,4135929⟩,
  ⟨3875985,4135783⟩
]

theorem screenA101300Block03104_03136 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03104 screenA101300Boundary03136 screenA101300Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 3104 screenA101300Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows03136_03168 : List CellEndpoint := [
  ⟨3875829,4135637⟩,
  ⟨3875674,4135490⟩,
  ⟨3875519,4135344⟩,
  ⟨3875364,4135197⟩,
  ⟨3875209,4135051⟩,
  ⟨3875054,4134905⟩,
  ⟨3874899,4134759⟩,
  ⟨3874744,4134612⟩,
  ⟨3874589,4134466⟩,
  ⟨3874434,4134320⟩,
  ⟨3874279,4134174⟩,
  ⟨3874125,4134028⟩,
  ⟨3873970,4133882⟩,
  ⟨3873815,4133736⟩,
  ⟨3873661,4133590⟩,
  ⟨3873506,4133445⟩,
  ⟨3873351,4133299⟩,
  ⟨3873197,4133153⟩,
  ⟨3873042,4133007⟩,
  ⟨3872888,4132862⟩,
  ⟨3872734,4132716⟩,
  ⟨3872579,4132571⟩,
  ⟨3872425,4132425⟩,
  ⟨3872271,4132279⟩,
  ⟨3872117,4132134⟩,
  ⟨3871962,4131989⟩,
  ⟨3871808,4131843⟩,
  ⟨3871654,4131698⟩,
  ⟨3871500,4131553⟩,
  ⟨3871346,4131407⟩,
  ⟨3871192,4131262⟩,
  ⟨3871038,4131117⟩
]

theorem screenA101300Block03136_03168 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03136 screenA101300Boundary03168 screenA101300Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 3136 screenA101300Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows03168_03200 : List CellEndpoint := [
  ⟨3870884,4130972⟩,
  ⟨3870731,4130827⟩,
  ⟨3870577,4130682⟩,
  ⟨3870423,4130537⟩,
  ⟨3870269,4130392⟩,
  ⟨3870116,4130247⟩,
  ⟨3869962,4130102⟩,
  ⟨3869809,4129957⟩,
  ⟨3869655,4129812⟩,
  ⟨3869502,4129667⟩,
  ⟨3869348,4129523⟩,
  ⟨3869195,4129378⟩,
  ⟨3869042,4129233⟩,
  ⟨3868888,4129089⟩,
  ⟨3868735,4128944⟩,
  ⟨3868582,4128800⟩,
  ⟨3868429,4128655⟩,
  ⟨3868275,4128511⟩,
  ⟨3868122,4128366⟩,
  ⟨3867969,4128222⟩,
  ⟨3867816,4128078⟩,
  ⟨3867663,4127934⟩,
  ⟨3867510,4127789⟩,
  ⟨3867358,4127645⟩,
  ⟨3867205,4127501⟩,
  ⟨3867052,4127357⟩,
  ⟨3866899,4127213⟩,
  ⟨3866746,4127069⟩,
  ⟨3866594,4126925⟩,
  ⟨3866441,4126781⟩,
  ⟨3866289,4126637⟩,
  ⟨3866136,4126493⟩
]

theorem screenA101300Block03168_03200 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03168 screenA101300Boundary03200 screenA101300Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 3168 screenA101300Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows03200_03232 : List CellEndpoint := [
  ⟨3865984,4126349⟩,
  ⟨3865831,4126205⟩,
  ⟨3865679,4126062⟩,
  ⟨3865526,4125918⟩,
  ⟨3865374,4125774⟩,
  ⟨3865222,4125631⟩,
  ⟨3865070,4125487⟩,
  ⟨3864917,4125344⟩,
  ⟨3864765,4125200⟩,
  ⟨3864613,4125057⟩,
  ⟨3864461,4124913⟩,
  ⟨3864309,4124770⟩,
  ⟨3864157,4124627⟩,
  ⟨3864005,4124483⟩,
  ⟨3863853,4124340⟩,
  ⟨3863701,4124197⟩,
  ⟨3863549,4124054⟩,
  ⟨3863398,4123910⟩,
  ⟨3863246,4123767⟩,
  ⟨3863094,4123624⟩,
  ⟨3862943,4123481⟩,
  ⟨3862791,4123338⟩,
  ⟨3862639,4123195⟩,
  ⟨3862488,4123052⟩,
  ⟨3862336,4122910⟩,
  ⟨3862185,4122767⟩,
  ⟨3862033,4122624⟩,
  ⟨3861882,4122481⟩,
  ⟨3861731,4122339⟩,
  ⟨3861580,4122196⟩,
  ⟨3861428,4122053⟩,
  ⟨3861277,4121911⟩
]

theorem screenA101300Block03200_03232 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03200 screenA101300Boundary03232 screenA101300Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 3200 screenA101300Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows03232_03264 : List CellEndpoint := [
  ⟨3861126,4121768⟩,
  ⟨3860975,4121626⟩,
  ⟨3860824,4121483⟩,
  ⟨3860673,4121341⟩,
  ⟨3860522,4121198⟩,
  ⟨3860371,4121056⟩,
  ⟨3860220,4120914⟩,
  ⟨3860069,4120771⟩,
  ⟨3859918,4120629⟩,
  ⟨3859767,4120487⟩,
  ⟨3859617,4120345⟩,
  ⟨3859466,4120203⟩,
  ⟨3859315,4120061⟩,
  ⟨3859165,4119919⟩,
  ⟨3859014,4119777⟩,
  ⟨3858864,4119635⟩,
  ⟨3858713,4119493⟩,
  ⟨3858563,4119351⟩,
  ⟨3858412,4119209⟩,
  ⟨3858262,4119067⟩,
  ⟨3858112,4118926⟩,
  ⟨3857961,4118784⟩,
  ⟨3857811,4118642⟩,
  ⟨3857661,4118500⟩,
  ⟨3857511,4118359⟩,
  ⟨3857360,4118217⟩,
  ⟨3857210,4118076⟩,
  ⟨3857060,4117934⟩,
  ⟨3856910,4117793⟩,
  ⟨3856760,4117651⟩,
  ⟨3856610,4117510⟩,
  ⟨3856461,4117369⟩
]

theorem screenA101300Block03232_03264 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03232 screenA101300Boundary03264 screenA101300Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 3232 screenA101300Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows03264_03296 : List CellEndpoint := [
  ⟨3856311,4117227⟩,
  ⟨3856161,4117086⟩,
  ⟨3856011,4116945⟩,
  ⟨3855861,4116804⟩,
  ⟨3855712,4116663⟩,
  ⟨3855562,4116522⟩,
  ⟨3855413,4116381⟩,
  ⟨3855263,4116240⟩,
  ⟨3855113,4116099⟩,
  ⟨3854964,4115958⟩,
  ⟨3854815,4115817⟩,
  ⟨3854665,4115676⟩,
  ⟨3854516,4115535⟩,
  ⟨3854366,4115394⟩,
  ⟨3854217,4115254⟩,
  ⟨3854068,4115113⟩,
  ⟨3853919,4114972⟩,
  ⟨3853770,4114832⟩,
  ⟨3853621,4114691⟩,
  ⟨3853471,4114550⟩,
  ⟨3853322,4114410⟩,
  ⟨3853173,4114269⟩,
  ⟨3853024,4114129⟩,
  ⟨3852876,4113989⟩,
  ⟨3852727,4113848⟩,
  ⟨3852578,4113708⟩,
  ⟨3852429,4113568⟩,
  ⟨3852280,4113427⟩,
  ⟨3852132,4113287⟩,
  ⟨3851983,4113147⟩,
  ⟨3851834,4113007⟩,
  ⟨3851686,4112867⟩
]

theorem screenA101300Block03264_03296 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03264 screenA101300Boundary03296 screenA101300Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 3264 screenA101300Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows03296_03328 : List CellEndpoint := [
  ⟨3851537,4112727⟩,
  ⟨3851389,4112587⟩,
  ⟨3851240,4112447⟩,
  ⟨3851092,4112307⟩,
  ⟨3850943,4112167⟩,
  ⟨3850795,4112027⟩,
  ⟨3850647,4111887⟩,
  ⟨3850498,4111747⟩,
  ⟨3850350,4111608⟩,
  ⟨3850202,4111468⟩,
  ⟨3850054,4111328⟩,
  ⟨3849906,4111189⟩,
  ⟨3849758,4111049⟩,
  ⟨3849610,4110909⟩,
  ⟨3849462,4110770⟩,
  ⟨3849314,4110630⟩,
  ⟨3849166,4110491⟩,
  ⟨3849018,4110352⟩,
  ⟨3848870,4110212⟩,
  ⟨3848722,4110073⟩,
  ⟨3848574,4109934⟩,
  ⟨3848427,4109794⟩,
  ⟨3848279,4109655⟩,
  ⟨3848131,4109516⟩,
  ⟨3847984,4109377⟩,
  ⟨3847836,4109238⟩,
  ⟨3847689,4109099⟩,
  ⟨3847541,4108960⟩,
  ⟨3847394,4108821⟩,
  ⟨3847246,4108682⟩,
  ⟨3847099,4108543⟩,
  ⟨3846952,4108404⟩
]

theorem screenA101300Block03296_03328 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03296 screenA101300Boundary03328 screenA101300Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 3296 screenA101300Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows03328_03360 : List CellEndpoint := [
  ⟨3846804,4108265⟩,
  ⟨3846657,4108126⟩,
  ⟨3846510,4107987⟩,
  ⟨3846363,4107849⟩,
  ⟨3846216,4107710⟩,
  ⟨3846069,4107571⟩,
  ⟨3845922,4107433⟩,
  ⟨3845775,4107294⟩,
  ⟨3845628,4107156⟩,
  ⟨3845481,4107017⟩,
  ⟨3845334,4106879⟩,
  ⟨3845187,4106740⟩,
  ⟨3845040,4106602⟩,
  ⟨3844893,4106463⟩,
  ⟨3844747,4106325⟩,
  ⟨3844600,4106187⟩,
  ⟨3844453,4106049⟩,
  ⟨3844307,4105910⟩,
  ⟨3844160,4105772⟩,
  ⟨3844013,4105634⟩,
  ⟨3843867,4105496⟩,
  ⟨3843720,4105358⟩,
  ⟨3843574,4105220⟩,
  ⟨3843428,4105082⟩,
  ⟨3843281,4104944⟩,
  ⟨3843135,4104806⟩,
  ⟨3842989,4104668⟩,
  ⟨3842842,4104530⟩,
  ⟨3842696,4104393⟩,
  ⟨3842550,4104255⟩,
  ⟨3842404,4104117⟩,
  ⟨3842258,4103979⟩
]

theorem screenA101300Block03328_03360 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03328 screenA101300Boundary03360 screenA101300Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 3328 screenA101300Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows03360_03392 : List CellEndpoint := [
  ⟨3842112,4103842⟩,
  ⟨3841966,4103704⟩,
  ⟨3841820,4103567⟩,
  ⟨3841674,4103429⟩,
  ⟨3841528,4103291⟩,
  ⟨3841382,4103154⟩,
  ⟨3841236,4103017⟩,
  ⟨3841091,4102879⟩,
  ⟨3840945,4102742⟩,
  ⟨3840799,4102604⟩,
  ⟨3840653,4102467⟩,
  ⟨3840508,4102330⟩,
  ⟨3840362,4102193⟩,
  ⟨3840217,4102056⟩,
  ⟨3840071,4101918⟩,
  ⟨3839926,4101781⟩,
  ⟨3839780,4101644⟩,
  ⟨3839635,4101507⟩,
  ⟨3839490,4101370⟩,
  ⟨3839344,4101233⟩,
  ⟨3839199,4101096⟩,
  ⟨3839054,4100959⟩,
  ⟨3838909,4100823⟩,
  ⟨3838763,4100686⟩,
  ⟨3838618,4100549⟩,
  ⟨3838473,4100412⟩,
  ⟨3838328,4100276⟩,
  ⟨3838183,4100139⟩,
  ⟨3838038,4100002⟩,
  ⟨3837893,4099866⟩,
  ⟨3837748,4099729⟩,
  ⟨3837603,4099593⟩
]

theorem screenA101300Block03360_03392 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03360 screenA101300Boundary03392 screenA101300Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 3360 screenA101300Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows03392_03424 : List CellEndpoint := [
  ⟨3837459,4099456⟩,
  ⟨3837314,4099320⟩,
  ⟨3837169,4099183⟩,
  ⟨3837024,4099047⟩,
  ⟨3836880,4098910⟩,
  ⟨3836735,4098774⟩,
  ⟨3836590,4098638⟩,
  ⟨3836446,4098502⟩,
  ⟨3836301,4098365⟩,
  ⟨3836157,4098229⟩,
  ⟨3836012,4098093⟩,
  ⟨3835868,4097957⟩,
  ⟨3835724,4097821⟩,
  ⟨3835579,4097685⟩,
  ⟨3835435,4097549⟩,
  ⟨3835291,4097413⟩,
  ⟨3835146,4097277⟩,
  ⟨3835002,4097141⟩,
  ⟨3834858,4097005⟩,
  ⟨3834714,4096870⟩,
  ⟨3834570,4096734⟩,
  ⟨3834426,4096598⟩,
  ⟨3834282,4096462⟩,
  ⟨3834138,4096327⟩,
  ⟨3833994,4096191⟩,
  ⟨3833850,4096056⟩,
  ⟨3833706,4095920⟩,
  ⟨3833562,4095784⟩,
  ⟨3833419,4095649⟩,
  ⟨3833275,4095513⟩,
  ⟨3833131,4095378⟩,
  ⟨3832988,4095243⟩
]

theorem screenA101300Block03392_03424 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03392 screenA101300Boundary03424 screenA101300Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 3392 screenA101300Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows03424_03456 : List CellEndpoint := [
  ⟨3832844,4095107⟩,
  ⟨3832700,4094972⟩,
  ⟨3832557,4094837⟩,
  ⟨3832413,4094702⟩,
  ⟨3832270,4094566⟩,
  ⟨3832126,4094431⟩,
  ⟨3831983,4094296⟩,
  ⟨3831840,4094161⟩,
  ⟨3831696,4094026⟩,
  ⟨3831553,4093891⟩,
  ⟨3831410,4093756⟩,
  ⟨3831266,4093621⟩,
  ⟨3831123,4093486⟩,
  ⟨3830980,4093351⟩,
  ⟨3830837,4093216⟩,
  ⟨3830694,4093081⟩,
  ⟨3830551,4092947⟩,
  ⟨3830408,4092812⟩,
  ⟨3830265,4092677⟩,
  ⟨3830122,4092543⟩,
  ⟨3829979,4092408⟩,
  ⟨3829836,4092273⟩,
  ⟨3829694,4092139⟩,
  ⟨3829551,4092004⟩,
  ⟨3829408,4091870⟩,
  ⟨3829265,4091735⟩,
  ⟨3829123,4091601⟩,
  ⟨3828980,4091466⟩,
  ⟨3828837,4091332⟩,
  ⟨3828695,4091198⟩,
  ⟨3828552,4091063⟩,
  ⟨3828410,4090929⟩
]

theorem screenA101300Block03424_03456 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03424 screenA101300Boundary03456 screenA101300Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 3424 screenA101300Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows03456_03488 : List CellEndpoint := [
  ⟨3828267,4090795⟩,
  ⟨3828125,4090661⟩,
  ⟨3827983,4090527⟩,
  ⟨3827840,4090393⟩,
  ⟨3827698,4090258⟩,
  ⟨3827556,4090124⟩,
  ⟨3827413,4089990⟩,
  ⟨3827271,4089856⟩,
  ⟨3827129,4089723⟩,
  ⟨3826987,4089589⟩,
  ⟨3826845,4089455⟩,
  ⟨3826703,4089321⟩,
  ⟨3826561,4089187⟩,
  ⟨3826419,4089053⟩,
  ⟨3826277,4088920⟩,
  ⟨3826135,4088786⟩,
  ⟨3825993,4088652⟩,
  ⟨3825851,4088519⟩,
  ⟨3825709,4088385⟩,
  ⟨3825568,4088251⟩,
  ⟨3825426,4088118⟩,
  ⟨3825284,4087984⟩,
  ⟨3825143,4087851⟩,
  ⟨3825001,4087718⟩,
  ⟨3824859,4087584⟩,
  ⟨3824718,4087451⟩,
  ⟨3824576,4087318⟩,
  ⟨3824435,4087184⟩,
  ⟨3824293,4087051⟩,
  ⟨3824152,4086918⟩,
  ⟨3824011,4086785⟩,
  ⟨3823869,4086651⟩
]

theorem screenA101300Block03456_03488 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03456 screenA101300Boundary03488 screenA101300Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 3456 screenA101300Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows03488_03520 : List CellEndpoint := [
  ⟨3823728,4086518⟩,
  ⟨3823587,4086385⟩,
  ⟨3823446,4086252⟩,
  ⟨3823304,4086119⟩,
  ⟨3823163,4085986⟩,
  ⟨3823022,4085853⟩,
  ⟨3822881,4085720⟩,
  ⟨3822740,4085587⟩,
  ⟨3822599,4085455⟩,
  ⟨3822458,4085322⟩,
  ⟨3822317,4085189⟩,
  ⟨3822176,4085056⟩,
  ⟨3822035,4084924⟩,
  ⟨3821894,4084791⟩,
  ⟨3821754,4084658⟩,
  ⟨3821613,4084526⟩,
  ⟨3821472,4084393⟩,
  ⟨3821331,4084261⟩,
  ⟨3821191,4084128⟩,
  ⟨3821050,4083996⟩,
  ⟨3820910,4083863⟩,
  ⟨3820769,4083731⟩,
  ⟨3820629,4083598⟩,
  ⟨3820488,4083466⟩,
  ⟨3820348,4083334⟩,
  ⟨3820207,4083202⟩,
  ⟨3820067,4083069⟩,
  ⟨3819927,4082937⟩,
  ⟨3819786,4082805⟩,
  ⟨3819646,4082673⟩,
  ⟨3819506,4082541⟩,
  ⟨3819366,4082409⟩
]

theorem screenA101300Block03488_03520 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03488 screenA101300Boundary03520 screenA101300Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 3488 screenA101300Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows03520_03552 : List CellEndpoint := [
  ⟨3819225,4082277⟩,
  ⟨3819085,4082145⟩,
  ⟨3818945,4082013⟩,
  ⟨3818805,4081881⟩,
  ⟨3818665,4081749⟩,
  ⟨3818525,4081617⟩,
  ⟨3818385,4081485⟩,
  ⟨3818245,4081353⟩,
  ⟨3818105,4081222⟩,
  ⟨3817966,4081090⟩,
  ⟨3817826,4080958⟩,
  ⟨3817686,4080827⟩,
  ⟨3817546,4080695⟩,
  ⟨3817407,4080563⟩,
  ⟨3817267,4080432⟩,
  ⟨3817127,4080300⟩,
  ⟨3816988,4080169⟩,
  ⟨3816848,4080037⟩,
  ⟨3816709,4079906⟩,
  ⟨3816569,4079775⟩,
  ⟨3816430,4079643⟩,
  ⟨3816290,4079512⟩,
  ⟨3816151,4079381⟩,
  ⟨3816011,4079249⟩,
  ⟨3815872,4079118⟩,
  ⟨3815733,4078987⟩,
  ⟨3815594,4078856⟩,
  ⟨3815454,4078725⟩,
  ⟨3815315,4078594⟩,
  ⟨3815176,4078462⟩,
  ⟨3815037,4078331⟩,
  ⟨3814898,4078200⟩
]

theorem screenA101300Block03520_03552 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03520 screenA101300Boundary03552 screenA101300Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 3520 screenA101300Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows03552_03584 : List CellEndpoint := [
  ⟨3814759,4078070⟩,
  ⟨3814620,4077939⟩,
  ⟨3814481,4077808⟩,
  ⟨3814342,4077677⟩,
  ⟨3814203,4077546⟩,
  ⟨3814064,4077415⟩,
  ⟨3813925,4077284⟩,
  ⟨3813786,4077154⟩,
  ⟨3813648,4077023⟩,
  ⟨3813509,4076892⟩,
  ⟨3813370,4076762⟩,
  ⟨3813232,4076631⟩,
  ⟨3813093,4076501⟩,
  ⟨3812954,4076370⟩,
  ⟨3812816,4076240⟩,
  ⟨3812677,4076109⟩,
  ⟨3812539,4075979⟩,
  ⟨3812400,4075848⟩,
  ⟨3812262,4075718⟩,
  ⟨3812123,4075588⟩,
  ⟨3811985,4075457⟩,
  ⟨3811847,4075327⟩,
  ⟨3811709,4075197⟩,
  ⟨3811570,4075067⟩,
  ⟨3811432,4074936⟩,
  ⟨3811294,4074806⟩,
  ⟨3811156,4074676⟩,
  ⟨3811018,4074546⟩,
  ⟨3810880,4074416⟩,
  ⟨3810741,4074286⟩,
  ⟨3810603,4074156⟩,
  ⟨3810465,4074026⟩
]

theorem screenA101300Block03552_03584 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03552 screenA101300Boundary03584 screenA101300Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 3552 screenA101300Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows03072_03136 : List CellEndpoint := screenA101300Rows03072_03104++screenA101300Rows03104_03136
theorem screenA101300Block03072_03136 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03072 screenA101300Boundary03136 screenA101300Rows03072_03136 :=
  screenA101300Block03072_03104.append screenA101300Block03104_03136

def screenA101300Rows03136_03200 : List CellEndpoint := screenA101300Rows03136_03168++screenA101300Rows03168_03200
theorem screenA101300Block03136_03200 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03136 screenA101300Boundary03200 screenA101300Rows03136_03200 :=
  screenA101300Block03136_03168.append screenA101300Block03168_03200

def screenA101300Rows03072_03200 : List CellEndpoint := screenA101300Rows03072_03136++screenA101300Rows03136_03200
theorem screenA101300Block03072_03200 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03072 screenA101300Boundary03200 screenA101300Rows03072_03200 :=
  screenA101300Block03072_03136.append screenA101300Block03136_03200

def screenA101300Rows03200_03264 : List CellEndpoint := screenA101300Rows03200_03232++screenA101300Rows03232_03264
theorem screenA101300Block03200_03264 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03200 screenA101300Boundary03264 screenA101300Rows03200_03264 :=
  screenA101300Block03200_03232.append screenA101300Block03232_03264

def screenA101300Rows03264_03328 : List CellEndpoint := screenA101300Rows03264_03296++screenA101300Rows03296_03328
theorem screenA101300Block03264_03328 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03264 screenA101300Boundary03328 screenA101300Rows03264_03328 :=
  screenA101300Block03264_03296.append screenA101300Block03296_03328

def screenA101300Rows03200_03328 : List CellEndpoint := screenA101300Rows03200_03264++screenA101300Rows03264_03328
theorem screenA101300Block03200_03328 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03200 screenA101300Boundary03328 screenA101300Rows03200_03328 :=
  screenA101300Block03200_03264.append screenA101300Block03264_03328

def screenA101300Rows03072_03328 : List CellEndpoint := screenA101300Rows03072_03200++screenA101300Rows03200_03328
theorem screenA101300Block03072_03328 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03072 screenA101300Boundary03328 screenA101300Rows03072_03328 :=
  screenA101300Block03072_03200.append screenA101300Block03200_03328

def screenA101300Rows03328_03392 : List CellEndpoint := screenA101300Rows03328_03360++screenA101300Rows03360_03392
theorem screenA101300Block03328_03392 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03328 screenA101300Boundary03392 screenA101300Rows03328_03392 :=
  screenA101300Block03328_03360.append screenA101300Block03360_03392

def screenA101300Rows03392_03456 : List CellEndpoint := screenA101300Rows03392_03424++screenA101300Rows03424_03456
theorem screenA101300Block03392_03456 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03392 screenA101300Boundary03456 screenA101300Rows03392_03456 :=
  screenA101300Block03392_03424.append screenA101300Block03424_03456

def screenA101300Rows03328_03456 : List CellEndpoint := screenA101300Rows03328_03392++screenA101300Rows03392_03456
theorem screenA101300Block03328_03456 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03328 screenA101300Boundary03456 screenA101300Rows03328_03456 :=
  screenA101300Block03328_03392.append screenA101300Block03392_03456

def screenA101300Rows03456_03520 : List CellEndpoint := screenA101300Rows03456_03488++screenA101300Rows03488_03520
theorem screenA101300Block03456_03520 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03456 screenA101300Boundary03520 screenA101300Rows03456_03520 :=
  screenA101300Block03456_03488.append screenA101300Block03488_03520

def screenA101300Rows03520_03584 : List CellEndpoint := screenA101300Rows03520_03552++screenA101300Rows03552_03584
theorem screenA101300Block03520_03584 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03520 screenA101300Boundary03584 screenA101300Rows03520_03584 :=
  screenA101300Block03520_03552.append screenA101300Block03552_03584

def screenA101300Rows03456_03584 : List CellEndpoint := screenA101300Rows03456_03520++screenA101300Rows03520_03584
theorem screenA101300Block03456_03584 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03456 screenA101300Boundary03584 screenA101300Rows03456_03584 :=
  screenA101300Block03456_03520.append screenA101300Block03520_03584

def screenA101300Rows03328_03584 : List CellEndpoint := screenA101300Rows03328_03456++screenA101300Rows03456_03584
theorem screenA101300Block03328_03584 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03328 screenA101300Boundary03584 screenA101300Rows03328_03584 :=
  screenA101300Block03328_03456.append screenA101300Block03456_03584

def screenA101300Rows03072_03584 : List CellEndpoint := screenA101300Rows03072_03328++screenA101300Rows03328_03584
theorem screenA101300Block03072_03584 : GridCertificateBlock screenA101300Parameters screenA101300Boundary03072 screenA101300Boundary03584 screenA101300Rows03072_03584 :=
  screenA101300Block03072_03328.append screenA101300Block03328_03584

end V8.RealModel.ScreenGrid
