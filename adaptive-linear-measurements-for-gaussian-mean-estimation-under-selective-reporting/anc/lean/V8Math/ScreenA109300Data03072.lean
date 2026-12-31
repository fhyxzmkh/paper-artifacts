import V8Math.ScreenA109300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA109300Rows03072_03104 : List CellEndpoint := [
  ⟨3904509,4162697⟩,
  ⟨3904352,4162548⟩,
  ⟨3904194,4162400⟩,
  ⟨3904037,4162251⟩,
  ⟨3903880,4162103⟩,
  ⟨3903723,4161954⟩,
  ⟨3903566,4161806⟩,
  ⟨3903408,4161658⟩,
  ⟨3903251,4161509⟩,
  ⟨3903094,4161361⟩,
  ⟨3902937,4161213⟩,
  ⟨3902780,4161065⟩,
  ⟨3902624,4160917⟩,
  ⟨3902467,4160769⟩,
  ⟨3902310,4160621⟩,
  ⟨3902153,4160473⟩,
  ⟨3901996,4160325⟩,
  ⟨3901840,4160177⟩,
  ⟨3901683,4160029⟩,
  ⟨3901527,4159881⟩,
  ⟨3901370,4159733⟩,
  ⟨3901214,4159586⟩,
  ⟨3901057,4159438⟩,
  ⟨3900901,4159290⟩,
  ⟨3900744,4159143⟩,
  ⟨3900588,4158995⟩,
  ⟨3900432,4158848⟩,
  ⟨3900276,4158700⟩,
  ⟨3900119,4158553⟩,
  ⟨3899963,4158405⟩,
  ⟨3899807,4158258⟩,
  ⟨3899651,4158111⟩
]

theorem screenA109300Block03072_03104 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03072 screenA109300Boundary03104 screenA109300Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 3072 screenA109300Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows03104_03136 : List CellEndpoint := [
  ⟨3899495,4157964⟩,
  ⟨3899339,4157816⟩,
  ⟨3899183,4157669⟩,
  ⟨3899027,4157522⟩,
  ⟨3898872,4157375⟩,
  ⟨3898716,4157228⟩,
  ⟨3898560,4157081⟩,
  ⟨3898404,4156934⟩,
  ⟨3898249,4156787⟩,
  ⟨3898093,4156640⟩,
  ⟨3897938,4156493⟩,
  ⟨3897782,4156347⟩,
  ⟨3897627,4156200⟩,
  ⟨3897471,4156053⟩,
  ⟨3897316,4155907⟩,
  ⟨3897161,4155760⟩,
  ⟨3897005,4155613⟩,
  ⟨3896850,4155467⟩,
  ⟨3896695,4155320⟩,
  ⟨3896540,4155174⟩,
  ⟨3896385,4155027⟩,
  ⟨3896230,4154881⟩,
  ⟨3896075,4154735⟩,
  ⟨3895920,4154589⟩,
  ⟨3895765,4154442⟩,
  ⟨3895610,4154296⟩,
  ⟨3895455,4154150⟩,
  ⟨3895300,4154004⟩,
  ⟨3895145,4153858⟩,
  ⟨3894991,4153712⟩,
  ⟨3894836,4153566⟩,
  ⟨3894681,4153420⟩
]

theorem screenA109300Block03104_03136 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03104 screenA109300Boundary03136 screenA109300Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 3104 screenA109300Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows03136_03168 : List CellEndpoint := [
  ⟨3894527,4153274⟩,
  ⟨3894372,4153128⟩,
  ⟨3894218,4152982⟩,
  ⟨3894063,4152837⟩,
  ⟨3893909,4152691⟩,
  ⟨3893755,4152545⟩,
  ⟨3893600,4152399⟩,
  ⟨3893446,4152254⟩,
  ⟨3893292,4152108⟩,
  ⟨3893138,4151963⟩,
  ⟨3892983,4151817⟩,
  ⟨3892829,4151672⟩,
  ⟨3892675,4151526⟩,
  ⟨3892521,4151381⟩,
  ⟨3892367,4151236⟩,
  ⟨3892213,4151091⟩,
  ⟨3892059,4150945⟩,
  ⟨3891906,4150800⟩,
  ⟨3891752,4150655⟩,
  ⟨3891598,4150510⟩,
  ⟨3891444,4150365⟩,
  ⟨3891291,4150220⟩,
  ⟨3891137,4150075⟩,
  ⟨3890984,4149930⟩,
  ⟨3890830,4149785⟩,
  ⟨3890677,4149640⟩,
  ⟨3890523,4149495⟩,
  ⟨3890370,4149351⟩,
  ⟨3890216,4149206⟩,
  ⟨3890063,4149061⟩,
  ⟨3889910,4148916⟩,
  ⟨3889756,4148772⟩
]

theorem screenA109300Block03136_03168 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03136 screenA109300Boundary03168 screenA109300Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 3136 screenA109300Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows03168_03200 : List CellEndpoint := [
  ⟨3889603,4148627⟩,
  ⟨3889450,4148483⟩,
  ⟨3889297,4148338⟩,
  ⟨3889144,4148194⟩,
  ⟨3888991,4148049⟩,
  ⟨3888838,4147905⟩,
  ⟨3888685,4147761⟩,
  ⟨3888532,4147616⟩,
  ⟨3888379,4147472⟩,
  ⟨3888226,4147328⟩,
  ⟨3888074,4147184⟩,
  ⟨3887921,4147040⟩,
  ⟨3887768,4146896⟩,
  ⟨3887616,4146752⟩,
  ⟨3887463,4146608⟩,
  ⟨3887311,4146464⟩,
  ⟨3887158,4146320⟩,
  ⟨3887006,4146176⟩,
  ⟨3886853,4146032⟩,
  ⟨3886701,4145888⟩,
  ⟨3886548,4145744⟩,
  ⟨3886396,4145601⟩,
  ⟨3886244,4145457⟩,
  ⟨3886092,4145313⟩,
  ⟨3885939,4145170⟩,
  ⟨3885787,4145026⟩,
  ⟨3885635,4144883⟩,
  ⟨3885483,4144739⟩,
  ⟨3885331,4144596⟩,
  ⟨3885179,4144453⟩,
  ⟨3885027,4144309⟩,
  ⟨3884875,4144166⟩
]

theorem screenA109300Block03168_03200 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03168 screenA109300Boundary03200 screenA109300Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 3168 screenA109300Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows03200_03232 : List CellEndpoint := [
  ⟨3884724,4144023⟩,
  ⟨3884572,4143879⟩,
  ⟨3884420,4143736⟩,
  ⟨3884268,4143593⟩,
  ⟨3884117,4143450⟩,
  ⟨3883965,4143307⟩,
  ⟨3883814,4143164⟩,
  ⟨3883662,4143021⟩,
  ⟨3883511,4142878⟩,
  ⟨3883359,4142735⟩,
  ⟨3883208,4142592⟩,
  ⟨3883056,4142449⟩,
  ⟨3882905,4142307⟩,
  ⟨3882754,4142164⟩,
  ⟨3882602,4142021⟩,
  ⟨3882451,4141878⟩,
  ⟨3882300,4141736⟩,
  ⟨3882149,4141593⟩,
  ⟨3881998,4141451⟩,
  ⟨3881847,4141308⟩,
  ⟨3881696,4141166⟩,
  ⟨3881545,4141023⟩,
  ⟨3881394,4140881⟩,
  ⟨3881243,4140739⟩,
  ⟨3881092,4140596⟩,
  ⟨3880941,4140454⟩,
  ⟨3880791,4140312⟩,
  ⟨3880640,4140170⟩,
  ⟨3880489,4140027⟩,
  ⟨3880339,4139885⟩,
  ⟨3880188,4139743⟩,
  ⟨3880038,4139601⟩
]

theorem screenA109300Block03200_03232 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03200 screenA109300Boundary03232 screenA109300Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 3200 screenA109300Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows03232_03264 : List CellEndpoint := [
  ⟨3879887,4139459⟩,
  ⟨3879737,4139317⟩,
  ⟨3879586,4139175⟩,
  ⟨3879436,4139033⟩,
  ⟨3879286,4138892⟩,
  ⟨3879135,4138750⟩,
  ⟨3878985,4138608⟩,
  ⟨3878835,4138466⟩,
  ⟨3878685,4138325⟩,
  ⟨3878535,4138183⟩,
  ⟨3878384,4138041⟩,
  ⟨3878234,4137900⟩,
  ⟨3878084,4137758⟩,
  ⟨3877934,4137617⟩,
  ⟨3877785,4137475⟩,
  ⟨3877635,4137334⟩,
  ⟨3877485,4137193⟩,
  ⟨3877335,4137051⟩,
  ⟨3877185,4136910⟩,
  ⟨3877036,4136769⟩,
  ⟨3876886,4136628⟩,
  ⟨3876736,4136486⟩,
  ⟨3876587,4136345⟩,
  ⟨3876437,4136204⟩,
  ⟨3876288,4136063⟩,
  ⟨3876138,4135922⟩,
  ⟨3875989,4135781⟩,
  ⟨3875839,4135640⟩,
  ⟨3875690,4135499⟩,
  ⟨3875541,4135359⟩,
  ⟨3875391,4135218⟩,
  ⟨3875242,4135077⟩
]

theorem screenA109300Block03232_03264 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03232 screenA109300Boundary03264 screenA109300Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 3232 screenA109300Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows03264_03296 : List CellEndpoint := [
  ⟨3875093,4134936⟩,
  ⟨3874944,4134796⟩,
  ⟨3874795,4134655⟩,
  ⟨3874646,4134514⟩,
  ⟨3874497,4134374⟩,
  ⟨3874348,4134233⟩,
  ⟨3874199,4134093⟩,
  ⟨3874050,4133952⟩,
  ⟨3873901,4133812⟩,
  ⟨3873752,4133671⟩,
  ⟨3873603,4133531⟩,
  ⟨3873455,4133391⟩,
  ⟨3873306,4133250⟩,
  ⟨3873157,4133110⟩,
  ⟨3873009,4132970⟩,
  ⟨3872860,4132830⟩,
  ⟨3872711,4132690⟩,
  ⟨3872563,4132550⟩,
  ⟨3872414,4132410⟩,
  ⟨3872266,4132270⟩,
  ⟨3872118,4132130⟩,
  ⟨3871969,4131990⟩,
  ⟨3871821,4131850⟩,
  ⟨3871673,4131710⟩,
  ⟨3871525,4131570⟩,
  ⟨3871376,4131430⟩,
  ⟨3871228,4131291⟩,
  ⟨3871080,4131151⟩,
  ⟨3870932,4131011⟩,
  ⟨3870784,4130872⟩,
  ⟨3870636,4130732⟩,
  ⟨3870488,4130592⟩
]

theorem screenA109300Block03264_03296 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03264 screenA109300Boundary03296 screenA109300Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 3264 screenA109300Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows03296_03328 : List CellEndpoint := [
  ⟨3870340,4130453⟩,
  ⟨3870192,4130313⟩,
  ⟨3870044,4130174⟩,
  ⟨3869897,4130035⟩,
  ⟨3869749,4129895⟩,
  ⟨3869601,4129756⟩,
  ⟨3869454,4129617⟩,
  ⟨3869306,4129477⟩,
  ⟨3869158,4129338⟩,
  ⟨3869011,4129199⟩,
  ⟨3868863,4129060⟩,
  ⟨3868716,4128921⟩,
  ⟨3868568,4128782⟩,
  ⟨3868421,4128643⟩,
  ⟨3868274,4128504⟩,
  ⟨3868126,4128365⟩,
  ⟨3867979,4128226⟩,
  ⟨3867832,4128087⟩,
  ⟨3867685,4127948⟩,
  ⟨3867538,4127809⟩,
  ⟨3867390,4127671⟩,
  ⟨3867243,4127532⟩,
  ⟨3867096,4127393⟩,
  ⟨3866949,4127255⟩,
  ⟨3866802,4127116⟩,
  ⟨3866655,4126978⟩,
  ⟨3866509,4126839⟩,
  ⟨3866362,4126701⟩,
  ⟨3866215,4126562⟩,
  ⟨3866068,4126424⟩,
  ⟨3865921,4126285⟩,
  ⟨3865775,4126147⟩
]

theorem screenA109300Block03296_03328 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03296 screenA109300Boundary03328 screenA109300Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 3296 screenA109300Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows03328_03360 : List CellEndpoint := [
  ⟨3865628,4126009⟩,
  ⟨3865482,4125870⟩,
  ⟨3865335,4125732⟩,
  ⟨3865188,4125594⟩,
  ⟨3865042,4125456⟩,
  ⟨3864896,4125318⟩,
  ⟨3864749,4125180⟩,
  ⟨3864603,4125042⟩,
  ⟨3864456,4124904⟩,
  ⟨3864310,4124766⟩,
  ⟨3864164,4124628⟩,
  ⟨3864018,4124490⟩,
  ⟨3863872,4124352⟩,
  ⟨3863725,4124214⟩,
  ⟨3863579,4124076⟩,
  ⟨3863433,4123939⟩,
  ⟨3863287,4123801⟩,
  ⟨3863141,4123663⟩,
  ⟨3862995,4123526⟩,
  ⟨3862849,4123388⟩,
  ⟨3862704,4123250⟩,
  ⟨3862558,4123113⟩,
  ⟨3862412,4122975⟩,
  ⟨3862266,4122838⟩,
  ⟨3862120,4122701⟩,
  ⟨3861975,4122563⟩,
  ⟨3861829,4122426⟩,
  ⟨3861684,4122289⟩,
  ⟨3861538,4122151⟩,
  ⟨3861392,4122014⟩,
  ⟨3861247,4121877⟩,
  ⟨3861102,4121740⟩
]

theorem screenA109300Block03328_03360 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03328 screenA109300Boundary03360 screenA109300Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 3328 screenA109300Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows03360_03392 : List CellEndpoint := [
  ⟨3860956,4121603⟩,
  ⟨3860811,4121465⟩,
  ⟨3860665,4121328⟩,
  ⟨3860520,4121191⟩,
  ⟨3860375,4121054⟩,
  ⟨3860230,4120918⟩,
  ⟨3860085,4120781⟩,
  ⟨3859939,4120644⟩,
  ⟨3859794,4120507⟩,
  ⟨3859649,4120370⟩,
  ⟨3859504,4120233⟩,
  ⟨3859359,4120097⟩,
  ⟨3859214,4119960⟩,
  ⟨3859069,4119823⟩,
  ⟨3858925,4119687⟩,
  ⟨3858780,4119550⟩,
  ⟨3858635,4119414⟩,
  ⟨3858490,4119277⟩,
  ⟨3858345,4119141⟩,
  ⟨3858201,4119004⟩,
  ⟨3858056,4118868⟩,
  ⟨3857911,4118732⟩,
  ⟨3857767,4118595⟩,
  ⟨3857622,4118459⟩,
  ⟨3857478,4118323⟩,
  ⟨3857333,4118187⟩,
  ⟨3857189,4118050⟩,
  ⟨3857045,4117914⟩,
  ⟨3856900,4117778⟩,
  ⟨3856756,4117642⟩,
  ⟨3856612,4117506⟩,
  ⟨3856468,4117370⟩
]

theorem screenA109300Block03360_03392 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03360 screenA109300Boundary03392 screenA109300Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 3360 screenA109300Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows03392_03424 : List CellEndpoint := [
  ⟨3856323,4117234⟩,
  ⟨3856179,4117098⟩,
  ⟨3856035,4116962⟩,
  ⟨3855891,4116826⟩,
  ⟨3855747,4116691⟩,
  ⟨3855603,4116555⟩,
  ⟨3855459,4116419⟩,
  ⟨3855315,4116283⟩,
  ⟨3855171,4116148⟩,
  ⟨3855027,4116012⟩,
  ⟨3854884,4115876⟩,
  ⟨3854740,4115741⟩,
  ⟨3854596,4115605⟩,
  ⟨3854452,4115470⟩,
  ⟨3854309,4115334⟩,
  ⟨3854165,4115199⟩,
  ⟨3854021,4115064⟩,
  ⟨3853878,4114928⟩,
  ⟨3853734,4114793⟩,
  ⟨3853591,4114658⟩,
  ⟨3853447,4114523⟩,
  ⟨3853304,4114387⟩,
  ⟨3853161,4114252⟩,
  ⟨3853017,4114117⟩,
  ⟨3852874,4113982⟩,
  ⟨3852731,4113847⟩,
  ⟨3852588,4113712⟩,
  ⟨3852444,4113577⟩,
  ⟨3852301,4113442⟩,
  ⟨3852158,4113307⟩,
  ⟨3852015,4113172⟩,
  ⟨3851872,4113037⟩
]

theorem screenA109300Block03392_03424 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03392 screenA109300Boundary03424 screenA109300Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 3392 screenA109300Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows03424_03456 : List CellEndpoint := [
  ⟨3851729,4112902⟩,
  ⟨3851586,4112768⟩,
  ⟨3851443,4112633⟩,
  ⟨3851300,4112498⟩,
  ⟨3851158,4112364⟩,
  ⟨3851015,4112229⟩,
  ⟨3850872,4112094⟩,
  ⟨3850729,4111960⟩,
  ⟨3850586,4111825⟩,
  ⟨3850444,4111691⟩,
  ⟨3850301,4111556⟩,
  ⟨3850159,4111422⟩,
  ⟨3850016,4111287⟩,
  ⟨3849874,4111153⟩,
  ⟨3849731,4111019⟩,
  ⟨3849589,4110884⟩,
  ⟨3849446,4110750⟩,
  ⟨3849304,4110616⟩,
  ⟨3849162,4110482⟩,
  ⟨3849019,4110348⟩,
  ⟨3848877,4110214⟩,
  ⟨3848735,4110080⟩,
  ⟨3848593,4109945⟩,
  ⟨3848450,4109811⟩,
  ⟨3848308,4109677⟩,
  ⟨3848166,4109544⟩,
  ⟨3848024,4109410⟩,
  ⟨3847882,4109276⟩,
  ⟨3847740,4109142⟩,
  ⟨3847598,4109008⟩,
  ⟨3847456,4108874⟩,
  ⟨3847315,4108741⟩
]

theorem screenA109300Block03424_03456 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03424 screenA109300Boundary03456 screenA109300Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 3424 screenA109300Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows03456_03488 : List CellEndpoint := [
  ⟨3847173,4108607⟩,
  ⟨3847031,4108473⟩,
  ⟨3846889,4108340⟩,
  ⟨3846747,4108206⟩,
  ⟨3846606,4108073⟩,
  ⟨3846464,4107939⟩,
  ⟨3846323,4107806⟩,
  ⟨3846181,4107672⟩,
  ⟨3846039,4107539⟩,
  ⟨3845898,4107405⟩,
  ⟨3845757,4107272⟩,
  ⟨3845615,4107139⟩,
  ⟨3845474,4107005⟩,
  ⟨3845332,4106872⟩,
  ⟨3845191,4106739⟩,
  ⟨3845050,4106606⟩,
  ⟨3844909,4106473⟩,
  ⟨3844767,4106340⟩,
  ⟨3844626,4106206⟩,
  ⟨3844485,4106073⟩,
  ⟨3844344,4105940⟩,
  ⟨3844203,4105807⟩,
  ⟨3844062,4105675⟩,
  ⟨3843921,4105542⟩,
  ⟨3843780,4105409⟩,
  ⟨3843639,4105276⟩,
  ⟨3843498,4105143⟩,
  ⟨3843357,4105010⟩,
  ⟨3843216,4104878⟩,
  ⟨3843076,4104745⟩,
  ⟨3842935,4104612⟩,
  ⟨3842794,4104480⟩
]

theorem screenA109300Block03456_03488 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03456 screenA109300Boundary03488 screenA109300Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 3456 screenA109300Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows03488_03520 : List CellEndpoint := [
  ⟨3842654,4104347⟩,
  ⟨3842513,4104215⟩,
  ⟨3842372,4104082⟩,
  ⟨3842232,4103950⟩,
  ⟨3842091,4103817⟩,
  ⟨3841951,4103685⟩,
  ⟨3841810,4103552⟩,
  ⟨3841670,4103420⟩,
  ⟨3841529,4103288⟩,
  ⟨3841389,4103155⟩,
  ⟨3841249,4103023⟩,
  ⟨3841109,4102891⟩,
  ⟨3840968,4102759⟩,
  ⟨3840828,4102627⟩,
  ⟨3840688,4102494⟩,
  ⟨3840548,4102362⟩,
  ⟨3840408,4102230⟩,
  ⟨3840268,4102098⟩,
  ⟨3840128,4101966⟩,
  ⟨3839988,4101834⟩,
  ⟨3839848,4101703⟩,
  ⟨3839708,4101571⟩,
  ⟨3839568,4101439⟩,
  ⟨3839428,4101307⟩,
  ⟨3839288,4101175⟩,
  ⟨3839148,4101043⟩,
  ⟨3839009,4100912⟩,
  ⟨3838869,4100780⟩,
  ⟨3838729,4100648⟩,
  ⟨3838590,4100517⟩,
  ⟨3838450,4100385⟩,
  ⟨3838310,4100254⟩
]

theorem screenA109300Block03488_03520 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03488 screenA109300Boundary03520 screenA109300Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 3488 screenA109300Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows03520_03552 : List CellEndpoint := [
  ⟨3838171,4100122⟩,
  ⟨3838031,4099991⟩,
  ⟨3837892,4099859⟩,
  ⟨3837752,4099728⟩,
  ⟨3837613,4099597⟩,
  ⟨3837474,4099465⟩,
  ⟨3837334,4099334⟩,
  ⟨3837195,4099203⟩,
  ⟨3837056,4099071⟩,
  ⟨3836917,4098940⟩,
  ⟨3836777,4098809⟩,
  ⟨3836638,4098678⟩,
  ⟨3836499,4098547⟩,
  ⟨3836360,4098416⟩,
  ⟨3836221,4098285⟩,
  ⟨3836082,4098154⟩,
  ⟨3835943,4098023⟩,
  ⟨3835804,4097892⟩,
  ⟨3835665,4097761⟩,
  ⟨3835526,4097630⟩,
  ⟨3835387,4097499⟩,
  ⟨3835249,4097368⟩,
  ⟨3835110,4097238⟩,
  ⟨3834971,4097107⟩,
  ⟨3834832,4096976⟩,
  ⟨3834694,4096845⟩,
  ⟨3834555,4096715⟩,
  ⟨3834417,4096584⟩,
  ⟨3834278,4096454⟩,
  ⟨3834140,4096323⟩,
  ⟨3834001,4096193⟩,
  ⟨3833863,4096062⟩
]

theorem screenA109300Block03520_03552 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03520 screenA109300Boundary03552 screenA109300Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 3520 screenA109300Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows03552_03584 : List CellEndpoint := [
  ⟨3833724,4095932⟩,
  ⟨3833586,4095801⟩,
  ⟨3833447,4095671⟩,
  ⟨3833309,4095541⟩,
  ⟨3833171,4095410⟩,
  ⟨3833033,4095280⟩,
  ⟨3832894,4095150⟩,
  ⟨3832756,4095019⟩,
  ⟨3832618,4094889⟩,
  ⟨3832480,4094759⟩,
  ⟨3832342,4094629⟩,
  ⟨3832204,4094499⟩,
  ⟨3832066,4094369⟩,
  ⟨3831928,4094239⟩,
  ⟨3831790,4094109⟩,
  ⟨3831652,4093979⟩,
  ⟨3831514,4093849⟩,
  ⟨3831376,4093719⟩,
  ⟨3831238,4093589⟩,
  ⟨3831101,4093460⟩,
  ⟨3830963,4093330⟩,
  ⟨3830825,4093200⟩,
  ⟨3830687,4093070⟩,
  ⟨3830550,4092941⟩,
  ⟨3830412,4092811⟩,
  ⟨3830275,4092681⟩,
  ⟨3830137,4092552⟩,
  ⟨3830000,4092422⟩,
  ⟨3829862,4092293⟩,
  ⟨3829725,4092163⟩,
  ⟨3829587,4092034⟩,
  ⟨3829450,4091904⟩
]

theorem screenA109300Block03552_03584 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03552 screenA109300Boundary03584 screenA109300Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 3552 screenA109300Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows03072_03136 : List CellEndpoint := screenA109300Rows03072_03104++screenA109300Rows03104_03136
theorem screenA109300Block03072_03136 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03072 screenA109300Boundary03136 screenA109300Rows03072_03136 :=
  screenA109300Block03072_03104.append screenA109300Block03104_03136

def screenA109300Rows03136_03200 : List CellEndpoint := screenA109300Rows03136_03168++screenA109300Rows03168_03200
theorem screenA109300Block03136_03200 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03136 screenA109300Boundary03200 screenA109300Rows03136_03200 :=
  screenA109300Block03136_03168.append screenA109300Block03168_03200

def screenA109300Rows03072_03200 : List CellEndpoint := screenA109300Rows03072_03136++screenA109300Rows03136_03200
theorem screenA109300Block03072_03200 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03072 screenA109300Boundary03200 screenA109300Rows03072_03200 :=
  screenA109300Block03072_03136.append screenA109300Block03136_03200

def screenA109300Rows03200_03264 : List CellEndpoint := screenA109300Rows03200_03232++screenA109300Rows03232_03264
theorem screenA109300Block03200_03264 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03200 screenA109300Boundary03264 screenA109300Rows03200_03264 :=
  screenA109300Block03200_03232.append screenA109300Block03232_03264

def screenA109300Rows03264_03328 : List CellEndpoint := screenA109300Rows03264_03296++screenA109300Rows03296_03328
theorem screenA109300Block03264_03328 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03264 screenA109300Boundary03328 screenA109300Rows03264_03328 :=
  screenA109300Block03264_03296.append screenA109300Block03296_03328

def screenA109300Rows03200_03328 : List CellEndpoint := screenA109300Rows03200_03264++screenA109300Rows03264_03328
theorem screenA109300Block03200_03328 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03200 screenA109300Boundary03328 screenA109300Rows03200_03328 :=
  screenA109300Block03200_03264.append screenA109300Block03264_03328

def screenA109300Rows03072_03328 : List CellEndpoint := screenA109300Rows03072_03200++screenA109300Rows03200_03328
theorem screenA109300Block03072_03328 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03072 screenA109300Boundary03328 screenA109300Rows03072_03328 :=
  screenA109300Block03072_03200.append screenA109300Block03200_03328

def screenA109300Rows03328_03392 : List CellEndpoint := screenA109300Rows03328_03360++screenA109300Rows03360_03392
theorem screenA109300Block03328_03392 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03328 screenA109300Boundary03392 screenA109300Rows03328_03392 :=
  screenA109300Block03328_03360.append screenA109300Block03360_03392

def screenA109300Rows03392_03456 : List CellEndpoint := screenA109300Rows03392_03424++screenA109300Rows03424_03456
theorem screenA109300Block03392_03456 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03392 screenA109300Boundary03456 screenA109300Rows03392_03456 :=
  screenA109300Block03392_03424.append screenA109300Block03424_03456

def screenA109300Rows03328_03456 : List CellEndpoint := screenA109300Rows03328_03392++screenA109300Rows03392_03456
theorem screenA109300Block03328_03456 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03328 screenA109300Boundary03456 screenA109300Rows03328_03456 :=
  screenA109300Block03328_03392.append screenA109300Block03392_03456

def screenA109300Rows03456_03520 : List CellEndpoint := screenA109300Rows03456_03488++screenA109300Rows03488_03520
theorem screenA109300Block03456_03520 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03456 screenA109300Boundary03520 screenA109300Rows03456_03520 :=
  screenA109300Block03456_03488.append screenA109300Block03488_03520

def screenA109300Rows03520_03584 : List CellEndpoint := screenA109300Rows03520_03552++screenA109300Rows03552_03584
theorem screenA109300Block03520_03584 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03520 screenA109300Boundary03584 screenA109300Rows03520_03584 :=
  screenA109300Block03520_03552.append screenA109300Block03552_03584

def screenA109300Rows03456_03584 : List CellEndpoint := screenA109300Rows03456_03520++screenA109300Rows03520_03584
theorem screenA109300Block03456_03584 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03456 screenA109300Boundary03584 screenA109300Rows03456_03584 :=
  screenA109300Block03456_03520.append screenA109300Block03520_03584

def screenA109300Rows03328_03584 : List CellEndpoint := screenA109300Rows03328_03456++screenA109300Rows03456_03584
theorem screenA109300Block03328_03584 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03328 screenA109300Boundary03584 screenA109300Rows03328_03584 :=
  screenA109300Block03328_03456.append screenA109300Block03456_03584

def screenA109300Rows03072_03584 : List CellEndpoint := screenA109300Rows03072_03328++screenA109300Rows03328_03584
theorem screenA109300Block03072_03584 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03072 screenA109300Boundary03584 screenA109300Rows03072_03584 :=
  screenA109300Block03072_03328.append screenA109300Block03328_03584

end V8.RealModel.ScreenGrid
