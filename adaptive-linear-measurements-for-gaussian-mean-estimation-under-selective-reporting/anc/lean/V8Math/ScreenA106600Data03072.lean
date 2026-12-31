import V8Math.ScreenA106600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA106600Rows03072_03104 : List CellEndpoint := [
  ⟨3898458,4156986⟩,
  ⟨3898300,4156838⟩,
  ⟨3898143,4156689⟩,
  ⟨3897985,4156540⟩,
  ⟨3897828,4156392⟩,
  ⟨3897670,4156243⟩,
  ⟨3897513,4156094⟩,
  ⟨3897356,4155946⟩,
  ⟨3897198,4155797⟩,
  ⟨3897041,4155649⟩,
  ⟨3896884,4155501⟩,
  ⟨3896727,4155352⟩,
  ⟨3896570,4155204⟩,
  ⟨3896413,4155056⟩,
  ⟨3896256,4154908⟩,
  ⟨3896099,4154759⟩,
  ⟨3895942,4154611⟩,
  ⟨3895785,4154463⟩,
  ⟨3895628,4154315⟩,
  ⟨3895471,4154167⟩,
  ⟨3895315,4154019⟩,
  ⟨3895158,4153871⟩,
  ⟨3895001,4153723⟩,
  ⟨3894845,4153576⟩,
  ⟨3894688,4153428⟩,
  ⟨3894531,4153280⟩,
  ⟨3894375,4153132⟩,
  ⟨3894219,4152985⟩,
  ⟨3894062,4152837⟩,
  ⟨3893906,4152690⟩,
  ⟨3893749,4152542⟩,
  ⟨3893593,4152395⟩
]

theorem screenA106600Block03072_03104 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03072 screenA106600Boundary03104 screenA106600Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 3072 screenA106600Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows03104_03136 : List CellEndpoint := [
  ⟨3893437,4152247⟩,
  ⟨3893281,4152100⟩,
  ⟨3893125,4151952⟩,
  ⟨3892969,4151805⟩,
  ⟨3892813,4151658⟩,
  ⟨3892657,4151511⟩,
  ⟨3892501,4151364⟩,
  ⟨3892345,4151216⟩,
  ⟨3892189,4151069⟩,
  ⟨3892033,4150922⟩,
  ⟨3891877,4150775⟩,
  ⟨3891722,4150628⟩,
  ⟨3891566,4150481⟩,
  ⟨3891410,4150334⟩,
  ⟨3891255,4150188⟩,
  ⟨3891099,4150041⟩,
  ⟨3890944,4149894⟩,
  ⟨3890788,4149747⟩,
  ⟨3890633,4149601⟩,
  ⟨3890477,4149454⟩,
  ⟨3890322,4149308⟩,
  ⟨3890167,4149161⟩,
  ⟨3890012,4149014⟩,
  ⟨3889856,4148868⟩,
  ⟨3889701,4148722⟩,
  ⟨3889546,4148575⟩,
  ⟨3889391,4148429⟩,
  ⟨3889236,4148283⟩,
  ⟨3889081,4148136⟩,
  ⟨3888926,4147990⟩,
  ⟨3888771,4147844⟩,
  ⟨3888617,4147698⟩
]

theorem screenA106600Block03104_03136 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03104 screenA106600Boundary03136 screenA106600Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 3104 screenA106600Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows03136_03168 : List CellEndpoint := [
  ⟨3888462,4147552⟩,
  ⟨3888307,4147406⟩,
  ⟨3888152,4147260⟩,
  ⟨3887998,4147114⟩,
  ⟨3887843,4146968⟩,
  ⟨3887688,4146822⟩,
  ⟨3887534,4146676⟩,
  ⟨3887379,4146530⟩,
  ⟨3887225,4146385⟩,
  ⟨3887071,4146239⟩,
  ⟨3886916,4146093⟩,
  ⟨3886762,4145948⟩,
  ⟨3886608,4145802⟩,
  ⟨3886453,4145657⟩,
  ⟨3886299,4145511⟩,
  ⟨3886145,4145366⟩,
  ⟨3885991,4145220⟩,
  ⟨3885837,4145075⟩,
  ⟨3885683,4144930⟩,
  ⟨3885529,4144784⟩,
  ⟨3885375,4144639⟩,
  ⟨3885221,4144494⟩,
  ⟨3885067,4144349⟩,
  ⟨3884913,4144203⟩,
  ⟨3884760,4144058⟩,
  ⟨3884606,4143913⟩,
  ⟨3884452,4143768⟩,
  ⟨3884299,4143623⟩,
  ⟨3884145,4143479⟩,
  ⟨3883992,4143334⟩,
  ⟨3883838,4143189⟩,
  ⟨3883685,4143044⟩
]

theorem screenA106600Block03136_03168 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03136 screenA106600Boundary03168 screenA106600Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 3136 screenA106600Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows03168_03200 : List CellEndpoint := [
  ⟨3883531,4142899⟩,
  ⟨3883378,4142755⟩,
  ⟨3883225,4142610⟩,
  ⟨3883071,4142465⟩,
  ⟨3882918,4142321⟩,
  ⟨3882765,4142176⟩,
  ⟨3882612,4142032⟩,
  ⟨3882459,4141887⟩,
  ⟨3882306,4141743⟩,
  ⟨3882153,4141598⟩,
  ⟨3882000,4141454⟩,
  ⟨3881847,4141310⟩,
  ⟨3881694,4141165⟩,
  ⟨3881541,4141021⟩,
  ⟨3881388,4140877⟩,
  ⟨3881235,4140733⟩,
  ⟨3881083,4140589⟩,
  ⟨3880930,4140445⟩,
  ⟨3880777,4140301⟩,
  ⟨3880625,4140157⟩,
  ⟨3880472,4140013⟩,
  ⟨3880320,4139869⟩,
  ⟨3880167,4139725⟩,
  ⟨3880015,4139581⟩,
  ⟨3879862,4139438⟩,
  ⟨3879710,4139294⟩,
  ⟨3879558,4139150⟩,
  ⟨3879405,4139006⟩,
  ⟨3879253,4138863⟩,
  ⟨3879101,4138719⟩,
  ⟨3878949,4138576⟩,
  ⟨3878797,4138432⟩
]

theorem screenA106600Block03168_03200 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03168 screenA106600Boundary03200 screenA106600Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 3168 screenA106600Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows03200_03232 : List CellEndpoint := [
  ⟨3878645,4138289⟩,
  ⟨3878493,4138145⟩,
  ⟨3878341,4138002⟩,
  ⟨3878189,4137859⟩,
  ⟨3878037,4137715⟩,
  ⟨3877885,4137572⟩,
  ⟨3877733,4137429⟩,
  ⟨3877582,4137286⟩,
  ⟨3877430,4137143⟩,
  ⟨3877278,4137000⟩,
  ⟨3877127,4136857⟩,
  ⟨3876975,4136714⟩,
  ⟨3876823,4136571⟩,
  ⟨3876672,4136428⟩,
  ⟨3876521,4136285⟩,
  ⟨3876369,4136142⟩,
  ⟨3876218,4135999⟩,
  ⟨3876066,4135856⟩,
  ⟨3875915,4135714⟩,
  ⟨3875764,4135571⟩,
  ⟨3875613,4135428⟩,
  ⟨3875461,4135286⟩,
  ⟨3875310,4135143⟩,
  ⟨3875159,4135001⟩,
  ⟨3875008,4134858⟩,
  ⟨3874857,4134716⟩,
  ⟨3874706,4134573⟩,
  ⟨3874555,4134431⟩,
  ⟨3874404,4134289⟩,
  ⟨3874254,4134146⟩,
  ⟨3874103,4134004⟩,
  ⟨3873952,4133862⟩
]

theorem screenA106600Block03200_03232 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03200 screenA106600Boundary03232 screenA106600Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 3200 screenA106600Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows03232_03264 : List CellEndpoint := [
  ⟨3873801,4133720⟩,
  ⟨3873651,4133578⟩,
  ⟨3873500,4133435⟩,
  ⟨3873350,4133293⟩,
  ⟨3873199,4133151⟩,
  ⟨3873048,4133009⟩,
  ⟨3872898,4132867⟩,
  ⟨3872748,4132726⟩,
  ⟨3872597,4132584⟩,
  ⟨3872447,4132442⟩,
  ⟨3872297,4132300⟩,
  ⟨3872146,4132158⟩,
  ⟨3871996,4132017⟩,
  ⟨3871846,4131875⟩,
  ⟨3871696,4131733⟩,
  ⟨3871546,4131592⟩,
  ⟨3871396,4131450⟩,
  ⟨3871246,4131309⟩,
  ⟨3871096,4131167⟩,
  ⟨3870946,4131026⟩,
  ⟨3870796,4130885⟩,
  ⟨3870646,4130743⟩,
  ⟨3870496,4130602⟩,
  ⟨3870346,4130461⟩,
  ⟨3870197,4130319⟩,
  ⟨3870047,4130178⟩,
  ⟨3869897,4130037⟩,
  ⟨3869748,4129896⟩,
  ⟨3869598,4129755⟩,
  ⟨3869449,4129614⟩,
  ⟨3869299,4129473⟩,
  ⟨3869150,4129332⟩
]

theorem screenA106600Block03232_03264 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03232 screenA106600Boundary03264 screenA106600Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 3232 screenA106600Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows03264_03296 : List CellEndpoint := [
  ⟨3869000,4129191⟩,
  ⟨3868851,4129050⟩,
  ⟨3868702,4128909⟩,
  ⟨3868552,4128768⟩,
  ⟨3868403,4128628⟩,
  ⟨3868254,4128487⟩,
  ⟨3868105,4128346⟩,
  ⟨3867956,4128206⟩,
  ⟨3867807,4128065⟩,
  ⟨3867658,4127924⟩,
  ⟨3867509,4127784⟩,
  ⟨3867360,4127643⟩,
  ⟨3867211,4127503⟩,
  ⟨3867062,4127363⟩,
  ⟨3866913,4127222⟩,
  ⟨3866764,4127082⟩,
  ⟨3866616,4126942⟩,
  ⟨3866467,4126801⟩,
  ⟨3866318,4126661⟩,
  ⟨3866169,4126521⟩,
  ⟨3866021,4126381⟩,
  ⟨3865872,4126241⟩,
  ⟨3865724,4126101⟩,
  ⟨3865575,4125961⟩,
  ⟨3865427,4125821⟩,
  ⟨3865279,4125681⟩,
  ⟨3865130,4125541⟩,
  ⟨3864982,4125401⟩,
  ⟨3864834,4125261⟩,
  ⟨3864685,4125121⟩,
  ⟨3864537,4124981⟩,
  ⟨3864389,4124842⟩
]

theorem screenA106600Block03264_03296 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03264 screenA106600Boundary03296 screenA106600Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 3264 screenA106600Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows03296_03328 : List CellEndpoint := [
  ⟨3864241,4124702⟩,
  ⟨3864093,4124562⟩,
  ⟨3863945,4124423⟩,
  ⟨3863797,4124283⟩,
  ⟨3863649,4124144⟩,
  ⟨3863501,4124004⟩,
  ⟨3863353,4123865⟩,
  ⟨3863205,4123725⟩,
  ⟨3863057,4123586⟩,
  ⟨3862910,4123447⟩,
  ⟨3862762,4123307⟩,
  ⟨3862614,4123168⟩,
  ⟨3862467,4123029⟩,
  ⟨3862319,4122890⟩,
  ⟨3862172,4122750⟩,
  ⟨3862024,4122611⟩,
  ⟨3861877,4122472⟩,
  ⟨3861729,4122333⟩,
  ⟨3861582,4122194⟩,
  ⟨3861434,4122055⟩,
  ⟨3861287,4121916⟩,
  ⟨3861140,4121777⟩,
  ⟨3860992,4121639⟩,
  ⟨3860845,4121500⟩,
  ⟨3860698,4121361⟩,
  ⟨3860551,4121222⟩,
  ⟨3860404,4121084⟩,
  ⟨3860257,4120945⟩,
  ⟨3860110,4120806⟩,
  ⟨3859963,4120668⟩,
  ⟨3859816,4120529⟩,
  ⟨3859669,4120391⟩
]

theorem screenA106600Block03296_03328 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03296 screenA106600Boundary03328 screenA106600Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 3296 screenA106600Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows03328_03360 : List CellEndpoint := [
  ⟨3859522,4120252⟩,
  ⟨3859375,4120114⟩,
  ⟨3859229,4119975⟩,
  ⟨3859082,4119837⟩,
  ⟨3858935,4119699⟩,
  ⟨3858789,4119560⟩,
  ⟨3858642,4119422⟩,
  ⟨3858495,4119284⟩,
  ⟨3858349,4119146⟩,
  ⟨3858202,4119007⟩,
  ⟨3858056,4118869⟩,
  ⟨3857909,4118731⟩,
  ⟨3857763,4118593⟩,
  ⟨3857617,4118455⟩,
  ⟨3857470,4118317⟩,
  ⟨3857324,4118179⟩,
  ⟨3857178,4118042⟩,
  ⟨3857032,4117904⟩,
  ⟨3856886,4117766⟩,
  ⟨3856739,4117628⟩,
  ⟨3856593,4117490⟩,
  ⟨3856447,4117353⟩,
  ⟨3856301,4117215⟩,
  ⟨3856155,4117077⟩,
  ⟨3856009,4116940⟩,
  ⟨3855864,4116802⟩,
  ⟨3855718,4116665⟩,
  ⟨3855572,4116527⟩,
  ⟨3855426,4116390⟩,
  ⟨3855280,4116252⟩,
  ⟨3855135,4116115⟩,
  ⟨3854989,4115978⟩
]

theorem screenA106600Block03328_03360 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03328 screenA106600Boundary03360 screenA106600Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 3328 screenA106600Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows03360_03392 : List CellEndpoint := [
  ⟨3854844,4115840⟩,
  ⟨3854698,4115703⟩,
  ⟨3854552,4115566⟩,
  ⟨3854407,4115429⟩,
  ⟨3854261,4115292⟩,
  ⟨3854116,4115155⟩,
  ⟨3853971,4115017⟩,
  ⟨3853825,4114880⟩,
  ⟨3853680,4114743⟩,
  ⟨3853535,4114606⟩,
  ⟨3853390,4114470⟩,
  ⟨3853244,4114333⟩,
  ⟨3853099,4114196⟩,
  ⟨3852954,4114059⟩,
  ⟨3852809,4113922⟩,
  ⟨3852664,4113785⟩,
  ⟨3852519,4113649⟩,
  ⟨3852374,4113512⟩,
  ⟨3852229,4113375⟩,
  ⟨3852084,4113239⟩,
  ⟨3851939,4113102⟩,
  ⟨3851795,4112966⟩,
  ⟨3851650,4112829⟩,
  ⟨3851505,4112693⟩,
  ⟨3851360,4112556⟩,
  ⟨3851216,4112420⟩,
  ⟨3851071,4112284⟩,
  ⟨3850926,4112147⟩,
  ⟨3850782,4112011⟩,
  ⟨3850637,4111875⟩,
  ⟨3850493,4111739⟩,
  ⟨3850349,4111603⟩
]

theorem screenA106600Block03360_03392 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03360 screenA106600Boundary03392 screenA106600Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 3360 screenA106600Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows03392_03424 : List CellEndpoint := [
  ⟨3850204,4111466⟩,
  ⟨3850060,4111330⟩,
  ⟨3849915,4111194⟩,
  ⟨3849771,4111058⟩,
  ⟨3849627,4110922⟩,
  ⟨3849483,4110786⟩,
  ⟨3849339,4110650⟩,
  ⟨3849194,4110515⟩,
  ⟨3849050,4110379⟩,
  ⟨3848906,4110243⟩,
  ⟨3848762,4110107⟩,
  ⟨3848618,4109971⟩,
  ⟨3848474,4109836⟩,
  ⟨3848330,4109700⟩,
  ⟨3848187,4109564⟩,
  ⟨3848043,4109429⟩,
  ⟨3847899,4109293⟩,
  ⟨3847755,4109158⟩,
  ⟨3847611,4109022⟩,
  ⟨3847468,4108887⟩,
  ⟨3847324,4108751⟩,
  ⟨3847181,4108616⟩,
  ⟨3847037,4108481⟩,
  ⟨3846893,4108345⟩,
  ⟨3846750,4108210⟩,
  ⟨3846606,4108075⟩,
  ⟨3846463,4107940⟩,
  ⟨3846320,4107805⟩,
  ⟨3846176,4107669⟩,
  ⟨3846033,4107534⟩,
  ⟨3845890,4107399⟩,
  ⟨3845746,4107264⟩
]

theorem screenA106600Block03392_03424 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03392 screenA106600Boundary03424 screenA106600Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 3392 screenA106600Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows03424_03456 : List CellEndpoint := [
  ⟨3845603,4107129⟩,
  ⟨3845460,4106994⟩,
  ⟨3845317,4106859⟩,
  ⟨3845174,4106725⟩,
  ⟨3845031,4106590⟩,
  ⟨3844888,4106455⟩,
  ⟨3844745,4106320⟩,
  ⟨3844602,4106185⟩,
  ⟨3844459,4106051⟩,
  ⟨3844316,4105916⟩,
  ⟨3844173,4105781⟩,
  ⟨3844031,4105647⟩,
  ⟨3843888,4105512⟩,
  ⟨3843745,4105378⟩,
  ⟨3843602,4105243⟩,
  ⟨3843460,4105109⟩,
  ⟨3843317,4104974⟩,
  ⟨3843175,4104840⟩,
  ⟨3843032,4104706⟩,
  ⟨3842890,4104571⟩,
  ⟨3842747,4104437⟩,
  ⟨3842605,4104303⟩,
  ⟨3842462,4104169⟩,
  ⟨3842320,4104034⟩,
  ⟨3842178,4103900⟩,
  ⟨3842035,4103766⟩,
  ⟨3841893,4103632⟩,
  ⟨3841751,4103498⟩,
  ⟨3841609,4103364⟩,
  ⟨3841467,4103230⟩,
  ⟨3841324,4103096⟩,
  ⟨3841182,4102962⟩
]

theorem screenA106600Block03424_03456 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03424 screenA106600Boundary03456 screenA106600Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 3424 screenA106600Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows03456_03488 : List CellEndpoint := [
  ⟨3841040,4102828⟩,
  ⟨3840898,4102695⟩,
  ⟨3840756,4102561⟩,
  ⟨3840615,4102427⟩,
  ⟨3840473,4102293⟩,
  ⟨3840331,4102160⟩,
  ⟨3840189,4102026⟩,
  ⟨3840047,4101892⟩,
  ⟨3839906,4101759⟩,
  ⟨3839764,4101625⟩,
  ⟨3839622,4101492⟩,
  ⟨3839481,4101358⟩,
  ⟨3839339,4101225⟩,
  ⟨3839197,4101091⟩,
  ⟨3839056,4100958⟩,
  ⟨3838914,4100825⟩,
  ⟨3838773,4100691⟩,
  ⟨3838632,4100558⟩,
  ⟨3838490,4100425⟩,
  ⟨3838349,4100292⟩,
  ⟨3838208,4100158⟩,
  ⟨3838066,4100025⟩,
  ⟨3837925,4099892⟩,
  ⟨3837784,4099759⟩,
  ⟨3837643,4099626⟩,
  ⟨3837502,4099493⟩,
  ⟨3837360,4099360⟩,
  ⟨3837219,4099227⟩,
  ⟨3837078,4099094⟩,
  ⟨3836937,4098961⟩,
  ⟨3836796,4098829⟩,
  ⟨3836656,4098696⟩
]

theorem screenA106600Block03456_03488 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03456 screenA106600Boundary03488 screenA106600Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 3456 screenA106600Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows03488_03520 : List CellEndpoint := [
  ⟨3836515,4098563⟩,
  ⟨3836374,4098430⟩,
  ⟨3836233,4098298⟩,
  ⟨3836092,4098165⟩,
  ⟨3835952,4098032⟩,
  ⟨3835811,4097900⟩,
  ⟨3835670,4097767⟩,
  ⟨3835530,4097635⟩,
  ⟨3835389,4097502⟩,
  ⟨3835248,4097370⟩,
  ⟨3835108,4097237⟩,
  ⟨3834967,4097105⟩,
  ⟨3834827,4096973⟩,
  ⟨3834687,4096840⟩,
  ⟨3834546,4096708⟩,
  ⟨3834406,4096576⟩,
  ⟨3834266,4096444⟩,
  ⟨3834125,4096311⟩,
  ⟨3833985,4096179⟩,
  ⟨3833845,4096047⟩,
  ⟨3833705,4095915⟩,
  ⟨3833565,4095783⟩,
  ⟨3833425,4095651⟩,
  ⟨3833284,4095519⟩,
  ⟨3833144,4095387⟩,
  ⟨3833004,4095255⟩,
  ⟨3832865,4095123⟩,
  ⟨3832725,4094991⟩,
  ⟨3832585,4094860⟩,
  ⟨3832445,4094728⟩,
  ⟨3832305,4094596⟩,
  ⟨3832165,4094464⟩
]

theorem screenA106600Block03488_03520 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03488 screenA106600Boundary03520 screenA106600Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 3488 screenA106600Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows03520_03552 : List CellEndpoint := [
  ⟨3832026,4094333⟩,
  ⟨3831886,4094201⟩,
  ⟨3831746,4094069⟩,
  ⟨3831607,4093938⟩,
  ⟨3831467,4093806⟩,
  ⟨3831327,4093675⟩,
  ⟨3831188,4093543⟩,
  ⟨3831048,4093412⟩,
  ⟨3830909,4093281⟩,
  ⟨3830770,4093149⟩,
  ⟨3830630,4093018⟩,
  ⟨3830491,4092887⟩,
  ⟨3830351,4092755⟩,
  ⟨3830212,4092624⟩,
  ⟨3830073,4092493⟩,
  ⟨3829934,4092362⟩,
  ⟨3829795,4092230⟩,
  ⟨3829655,4092099⟩,
  ⟨3829516,4091968⟩,
  ⟨3829377,4091837⟩,
  ⟨3829238,4091706⟩,
  ⟨3829099,4091575⟩,
  ⟨3828960,4091444⟩,
  ⟨3828821,4091313⟩,
  ⟨3828682,4091183⟩,
  ⟨3828543,4091052⟩,
  ⟨3828405,4090921⟩,
  ⟨3828266,4090790⟩,
  ⟨3828127,4090659⟩,
  ⟨3827988,4090529⟩,
  ⟨3827850,4090398⟩,
  ⟨3827711,4090267⟩
]

theorem screenA106600Block03520_03552 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03520 screenA106600Boundary03552 screenA106600Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 3520 screenA106600Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows03552_03584 : List CellEndpoint := [
  ⟨3827572,4090137⟩,
  ⟨3827434,4090006⟩,
  ⟨3827295,4089876⟩,
  ⟨3827157,4089745⟩,
  ⟨3827018,4089615⟩,
  ⟨3826880,4089484⟩,
  ⟨3826741,4089354⟩,
  ⟨3826603,4089223⟩,
  ⟨3826465,4089093⟩,
  ⟨3826326,4088963⟩,
  ⟨3826188,4088832⟩,
  ⟨3826050,4088702⟩,
  ⟨3825912,4088572⟩,
  ⟨3825773,4088442⟩,
  ⟨3825635,4088312⟩,
  ⟨3825497,4088182⟩,
  ⟨3825359,4088052⟩,
  ⟨3825221,4087921⟩,
  ⟨3825083,4087791⟩,
  ⟨3824945,4087661⟩,
  ⟨3824807,4087531⟩,
  ⟨3824669,4087402⟩,
  ⟨3824531,4087272⟩,
  ⟨3824394,4087142⟩,
  ⟨3824256,4087012⟩,
  ⟨3824118,4086882⟩,
  ⟨3823980,4086752⟩,
  ⟨3823843,4086623⟩,
  ⟨3823705,4086493⟩,
  ⟨3823567,4086363⟩,
  ⟨3823430,4086234⟩,
  ⟨3823292,4086104⟩
]

theorem screenA106600Block03552_03584 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03552 screenA106600Boundary03584 screenA106600Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 3552 screenA106600Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows03072_03136 : List CellEndpoint := screenA106600Rows03072_03104++screenA106600Rows03104_03136
theorem screenA106600Block03072_03136 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03072 screenA106600Boundary03136 screenA106600Rows03072_03136 :=
  screenA106600Block03072_03104.append screenA106600Block03104_03136

def screenA106600Rows03136_03200 : List CellEndpoint := screenA106600Rows03136_03168++screenA106600Rows03168_03200
theorem screenA106600Block03136_03200 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03136 screenA106600Boundary03200 screenA106600Rows03136_03200 :=
  screenA106600Block03136_03168.append screenA106600Block03168_03200

def screenA106600Rows03072_03200 : List CellEndpoint := screenA106600Rows03072_03136++screenA106600Rows03136_03200
theorem screenA106600Block03072_03200 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03072 screenA106600Boundary03200 screenA106600Rows03072_03200 :=
  screenA106600Block03072_03136.append screenA106600Block03136_03200

def screenA106600Rows03200_03264 : List CellEndpoint := screenA106600Rows03200_03232++screenA106600Rows03232_03264
theorem screenA106600Block03200_03264 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03200 screenA106600Boundary03264 screenA106600Rows03200_03264 :=
  screenA106600Block03200_03232.append screenA106600Block03232_03264

def screenA106600Rows03264_03328 : List CellEndpoint := screenA106600Rows03264_03296++screenA106600Rows03296_03328
theorem screenA106600Block03264_03328 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03264 screenA106600Boundary03328 screenA106600Rows03264_03328 :=
  screenA106600Block03264_03296.append screenA106600Block03296_03328

def screenA106600Rows03200_03328 : List CellEndpoint := screenA106600Rows03200_03264++screenA106600Rows03264_03328
theorem screenA106600Block03200_03328 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03200 screenA106600Boundary03328 screenA106600Rows03200_03328 :=
  screenA106600Block03200_03264.append screenA106600Block03264_03328

def screenA106600Rows03072_03328 : List CellEndpoint := screenA106600Rows03072_03200++screenA106600Rows03200_03328
theorem screenA106600Block03072_03328 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03072 screenA106600Boundary03328 screenA106600Rows03072_03328 :=
  screenA106600Block03072_03200.append screenA106600Block03200_03328

def screenA106600Rows03328_03392 : List CellEndpoint := screenA106600Rows03328_03360++screenA106600Rows03360_03392
theorem screenA106600Block03328_03392 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03328 screenA106600Boundary03392 screenA106600Rows03328_03392 :=
  screenA106600Block03328_03360.append screenA106600Block03360_03392

def screenA106600Rows03392_03456 : List CellEndpoint := screenA106600Rows03392_03424++screenA106600Rows03424_03456
theorem screenA106600Block03392_03456 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03392 screenA106600Boundary03456 screenA106600Rows03392_03456 :=
  screenA106600Block03392_03424.append screenA106600Block03424_03456

def screenA106600Rows03328_03456 : List CellEndpoint := screenA106600Rows03328_03392++screenA106600Rows03392_03456
theorem screenA106600Block03328_03456 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03328 screenA106600Boundary03456 screenA106600Rows03328_03456 :=
  screenA106600Block03328_03392.append screenA106600Block03392_03456

def screenA106600Rows03456_03520 : List CellEndpoint := screenA106600Rows03456_03488++screenA106600Rows03488_03520
theorem screenA106600Block03456_03520 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03456 screenA106600Boundary03520 screenA106600Rows03456_03520 :=
  screenA106600Block03456_03488.append screenA106600Block03488_03520

def screenA106600Rows03520_03584 : List CellEndpoint := screenA106600Rows03520_03552++screenA106600Rows03552_03584
theorem screenA106600Block03520_03584 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03520 screenA106600Boundary03584 screenA106600Rows03520_03584 :=
  screenA106600Block03520_03552.append screenA106600Block03552_03584

def screenA106600Rows03456_03584 : List CellEndpoint := screenA106600Rows03456_03520++screenA106600Rows03520_03584
theorem screenA106600Block03456_03584 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03456 screenA106600Boundary03584 screenA106600Rows03456_03584 :=
  screenA106600Block03456_03520.append screenA106600Block03520_03584

def screenA106600Rows03328_03584 : List CellEndpoint := screenA106600Rows03328_03456++screenA106600Rows03456_03584
theorem screenA106600Block03328_03584 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03328 screenA106600Boundary03584 screenA106600Rows03328_03584 :=
  screenA106600Block03328_03456.append screenA106600Block03456_03584

def screenA106600Rows03072_03584 : List CellEndpoint := screenA106600Rows03072_03328++screenA106600Rows03328_03584
theorem screenA106600Block03072_03584 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03072 screenA106600Boundary03584 screenA106600Rows03072_03584 :=
  screenA106600Block03072_03328.append screenA106600Block03328_03584

end V8.RealModel.ScreenGrid
