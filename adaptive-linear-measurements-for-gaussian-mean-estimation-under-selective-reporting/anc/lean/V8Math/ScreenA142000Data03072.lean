import V8Math.ScreenA142000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA142000Rows03072_03104 : List CellEndpoint := [
  ⟨3971324,4225805⟩,
  ⟨3971169,4225659⟩,
  ⟨3971014,4225512⟩,
  ⟨3970859,4225366⟩,
  ⟨3970704,4225219⟩,
  ⟨3970549,4225073⟩,
  ⟨3970395,4224927⟩,
  ⟨3970240,4224780⟩,
  ⟨3970085,4224634⟩,
  ⟨3969931,4224488⟩,
  ⟨3969776,4224342⟩,
  ⟨3969621,4224196⟩,
  ⟨3969467,4224050⟩,
  ⟨3969312,4223903⟩,
  ⟨3969158,4223757⟩,
  ⟨3969004,4223611⟩,
  ⟨3968849,4223466⟩,
  ⟨3968695,4223320⟩,
  ⟨3968541,4223174⟩,
  ⟨3968387,4223028⟩,
  ⟨3968232,4222882⟩,
  ⟨3968078,4222737⟩,
  ⟨3967924,4222591⟩,
  ⟨3967770,4222445⟩,
  ⟨3967616,4222300⟩,
  ⟨3967462,4222154⟩,
  ⟨3967308,4222009⟩,
  ⟨3967155,4221863⟩,
  ⟨3967001,4221718⟩,
  ⟨3966847,4221572⟩,
  ⟨3966693,4221427⟩,
  ⟨3966540,4221282⟩
]

theorem screenA142000Block03072_03104 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03072 screenA142000Boundary03104 screenA142000Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 3072 screenA142000Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows03104_03136 : List CellEndpoint := [
  ⟨3966386,4221137⟩,
  ⟨3966232,4220991⟩,
  ⟨3966079,4220846⟩,
  ⟨3965925,4220701⟩,
  ⟨3965772,4220556⟩,
  ⟨3965619,4220411⟩,
  ⟨3965465,4220266⟩,
  ⟨3965312,4220121⟩,
  ⟨3965159,4219976⟩,
  ⟨3965005,4219831⟩,
  ⟨3964852,4219686⟩,
  ⟨3964699,4219542⟩,
  ⟨3964546,4219397⟩,
  ⟨3964393,4219252⟩,
  ⟨3964240,4219108⟩,
  ⟨3964087,4218963⟩,
  ⟨3963934,4218818⟩,
  ⟨3963781,4218674⟩,
  ⟨3963628,4218529⟩,
  ⟨3963476,4218385⟩,
  ⟨3963323,4218241⟩,
  ⟨3963170,4218096⟩,
  ⟨3963017,4217952⟩,
  ⟨3962865,4217808⟩,
  ⟨3962712,4217663⟩,
  ⟨3962560,4217519⟩,
  ⟨3962407,4217375⟩,
  ⟨3962255,4217231⟩,
  ⟨3962102,4217087⟩,
  ⟨3961950,4216943⟩,
  ⟨3961798,4216799⟩,
  ⟨3961645,4216655⟩
]

theorem screenA142000Block03104_03136 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03104 screenA142000Boundary03136 screenA142000Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 3104 screenA142000Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows03136_03168 : List CellEndpoint := [
  ⟨3961493,4216511⟩,
  ⟨3961341,4216367⟩,
  ⟨3961189,4216223⟩,
  ⟨3961037,4216079⟩,
  ⟨3960885,4215936⟩,
  ⟨3960733,4215792⟩,
  ⟨3960581,4215648⟩,
  ⟨3960429,4215505⟩,
  ⟨3960277,4215361⟩,
  ⟨3960125,4215218⟩,
  ⟨3959973,4215074⟩,
  ⟨3959822,4214931⟩,
  ⟨3959670,4214787⟩,
  ⟨3959518,4214644⟩,
  ⟨3959367,4214501⟩,
  ⟨3959215,4214357⟩,
  ⟨3959063,4214214⟩,
  ⟨3958912,4214071⟩,
  ⟨3958761,4213928⟩,
  ⟨3958609,4213785⟩,
  ⟨3958458,4213641⟩,
  ⟨3958306,4213498⟩,
  ⟨3958155,4213355⟩,
  ⟨3958004,4213212⟩,
  ⟨3957853,4213070⟩,
  ⟨3957702,4212927⟩,
  ⟨3957550,4212784⟩,
  ⟨3957399,4212641⟩,
  ⟨3957248,4212498⟩,
  ⟨3957097,4212356⟩,
  ⟨3956946,4212213⟩,
  ⟨3956796,4212070⟩
]

theorem screenA142000Block03136_03168 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03136 screenA142000Boundary03168 screenA142000Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 3136 screenA142000Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows03168_03200 : List CellEndpoint := [
  ⟨3956645,4211928⟩,
  ⟨3956494,4211785⟩,
  ⟨3956343,4211643⟩,
  ⟨3956192,4211500⟩,
  ⟨3956042,4211358⟩,
  ⟨3955891,4211215⟩,
  ⟨3955740,4211073⟩,
  ⟨3955590,4210931⟩,
  ⟨3955439,4210788⟩,
  ⟨3955289,4210646⟩,
  ⟨3955139,4210504⟩,
  ⟨3954988,4210362⟩,
  ⟨3954838,4210220⟩,
  ⟨3954687,4210078⟩,
  ⟨3954537,4209936⟩,
  ⟨3954387,4209794⟩,
  ⟨3954237,4209652⟩,
  ⟨3954087,4209510⟩,
  ⟨3953937,4209368⟩,
  ⟨3953787,4209226⟩,
  ⟨3953637,4209084⟩,
  ⟨3953487,4208943⟩,
  ⟨3953337,4208801⟩,
  ⟨3953187,4208659⟩,
  ⟨3953037,4208518⟩,
  ⟨3952887,4208376⟩,
  ⟨3952737,4208234⟩,
  ⟨3952588,4208093⟩,
  ⟨3952438,4207952⟩,
  ⟨3952288,4207810⟩,
  ⟨3952139,4207669⟩,
  ⟨3951989,4207527⟩
]

theorem screenA142000Block03168_03200 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03168 screenA142000Boundary03200 screenA142000Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 3168 screenA142000Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows03200_03232 : List CellEndpoint := [
  ⟨3951840,4207386⟩,
  ⟨3951690,4207245⟩,
  ⟨3951541,4207104⟩,
  ⟨3951391,4206962⟩,
  ⟨3951242,4206821⟩,
  ⟨3951093,4206680⟩,
  ⟨3950943,4206539⟩,
  ⟨3950794,4206398⟩,
  ⟨3950645,4206257⟩,
  ⟨3950496,4206116⟩,
  ⟨3950347,4205975⟩,
  ⟨3950198,4205834⟩,
  ⟨3950049,4205693⟩,
  ⟨3949900,4205553⟩,
  ⟨3949751,4205412⟩,
  ⟨3949602,4205271⟩,
  ⟨3949453,4205131⟩,
  ⟨3949304,4204990⟩,
  ⟨3949156,4204849⟩,
  ⟨3949007,4204709⟩,
  ⟨3948858,4204568⟩,
  ⟨3948710,4204428⟩,
  ⟨3948561,4204287⟩,
  ⟨3948412,4204147⟩,
  ⟨3948264,4204007⟩,
  ⟨3948115,4203866⟩,
  ⟨3947967,4203726⟩,
  ⟨3947819,4203586⟩,
  ⟨3947670,4203446⟩,
  ⟨3947522,4203305⟩,
  ⟨3947374,4203165⟩,
  ⟨3947225,4203025⟩
]

theorem screenA142000Block03200_03232 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03200 screenA142000Boundary03232 screenA142000Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 3200 screenA142000Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows03232_03264 : List CellEndpoint := [
  ⟨3947077,4202885⟩,
  ⟨3946929,4202745⟩,
  ⟨3946781,4202605⟩,
  ⟨3946633,4202465⟩,
  ⟨3946485,4202325⟩,
  ⟨3946337,4202186⟩,
  ⟨3946189,4202046⟩,
  ⟨3946041,4201906⟩,
  ⟨3945893,4201766⟩,
  ⟨3945745,4201627⟩,
  ⟨3945598,4201487⟩,
  ⟨3945450,4201347⟩,
  ⟨3945302,4201208⟩,
  ⟨3945154,4201068⟩,
  ⟨3945007,4200929⟩,
  ⟨3944859,4200789⟩,
  ⟨3944712,4200650⟩,
  ⟨3944564,4200510⟩,
  ⟨3944417,4200371⟩,
  ⟨3944269,4200232⟩,
  ⟨3944122,4200093⟩,
  ⟨3943975,4199953⟩,
  ⟨3943827,4199814⟩,
  ⟨3943680,4199675⟩,
  ⟨3943533,4199536⟩,
  ⟨3943386,4199397⟩,
  ⟨3943238,4199258⟩,
  ⟨3943091,4199119⟩,
  ⟨3942944,4198980⟩,
  ⟨3942797,4198841⟩,
  ⟨3942650,4198702⟩,
  ⟨3942503,4198563⟩
]

theorem screenA142000Block03232_03264 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03232 screenA142000Boundary03264 screenA142000Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 3232 screenA142000Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows03264_03296 : List CellEndpoint := [
  ⟨3942356,4198424⟩,
  ⟨3942210,4198286⟩,
  ⟨3942063,4198147⟩,
  ⟨3941916,4198008⟩,
  ⟨3941769,4197870⟩,
  ⟨3941623,4197731⟩,
  ⟨3941476,4197592⟩,
  ⟨3941329,4197454⟩,
  ⟨3941183,4197315⟩,
  ⟨3941036,4197177⟩,
  ⟨3940890,4197038⟩,
  ⟨3940743,4196900⟩,
  ⟨3940597,4196762⟩,
  ⟨3940450,4196623⟩,
  ⟨3940304,4196485⟩,
  ⟨3940158,4196347⟩,
  ⟨3940012,4196209⟩,
  ⟨3939865,4196071⟩,
  ⟨3939719,4195932⟩,
  ⟨3939573,4195794⟩,
  ⟨3939427,4195656⟩,
  ⟨3939281,4195518⟩,
  ⟨3939135,4195380⟩,
  ⟨3938989,4195242⟩,
  ⟨3938843,4195105⟩,
  ⟨3938697,4194967⟩,
  ⟨3938551,4194829⟩,
  ⟨3938405,4194691⟩,
  ⟨3938260,4194553⟩,
  ⟨3938114,4194416⟩,
  ⟨3937968,4194278⟩,
  ⟨3937822,4194140⟩
]

theorem screenA142000Block03264_03296 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03264 screenA142000Boundary03296 screenA142000Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 3264 screenA142000Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows03296_03328 : List CellEndpoint := [
  ⟨3937677,4194003⟩,
  ⟨3937531,4193865⟩,
  ⟨3937386,4193728⟩,
  ⟨3937240,4193590⟩,
  ⟨3937095,4193453⟩,
  ⟨3936949,4193315⟩,
  ⟨3936804,4193178⟩,
  ⟨3936659,4193041⟩,
  ⟨3936513,4192903⟩,
  ⟨3936368,4192766⟩,
  ⟨3936223,4192629⟩,
  ⟨3936078,4192492⟩,
  ⟨3935932,4192355⟩,
  ⟨3935787,4192218⟩,
  ⟨3935642,4192081⟩,
  ⟨3935497,4191943⟩,
  ⟨3935352,4191807⟩,
  ⟨3935207,4191670⟩,
  ⟨3935062,4191533⟩,
  ⟨3934917,4191396⟩,
  ⟨3934773,4191259⟩,
  ⟨3934628,4191122⟩,
  ⟨3934483,4190985⟩,
  ⟨3934338,4190849⟩,
  ⟨3934194,4190712⟩,
  ⟨3934049,4190575⟩,
  ⟨3933904,4190439⟩,
  ⟨3933760,4190302⟩,
  ⟨3933615,4190166⟩,
  ⟨3933471,4190029⟩,
  ⟨3933326,4189893⟩,
  ⟨3933182,4189756⟩
]

theorem screenA142000Block03296_03328 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03296 screenA142000Boundary03328 screenA142000Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 3296 screenA142000Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows03328_03360 : List CellEndpoint := [
  ⟨3933037,4189620⟩,
  ⟨3932893,4189483⟩,
  ⟨3932749,4189347⟩,
  ⟨3932605,4189211⟩,
  ⟨3932460,4189075⟩,
  ⟨3932316,4188938⟩,
  ⟨3932172,4188802⟩,
  ⟨3932028,4188666⟩,
  ⟨3931884,4188530⟩,
  ⟨3931740,4188394⟩,
  ⟨3931596,4188258⟩,
  ⟨3931452,4188122⟩,
  ⟨3931308,4187986⟩,
  ⟨3931164,4187850⟩,
  ⟨3931020,4187714⟩,
  ⟨3930876,4187578⟩,
  ⟨3930733,4187442⟩,
  ⟨3930589,4187307⟩,
  ⟨3930445,4187171⟩,
  ⟨3930302,4187035⟩,
  ⟨3930158,4186900⟩,
  ⟨3930014,4186764⟩,
  ⟨3929871,4186628⟩,
  ⟨3929727,4186493⟩,
  ⟨3929584,4186357⟩,
  ⟨3929440,4186222⟩,
  ⟨3929297,4186086⟩,
  ⟨3929154,4185951⟩,
  ⟨3929010,4185816⟩,
  ⟨3928867,4185680⟩,
  ⟨3928724,4185545⟩,
  ⟨3928581,4185410⟩
]

theorem screenA142000Block03328_03360 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03328 screenA142000Boundary03360 screenA142000Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 3328 screenA142000Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows03360_03392 : List CellEndpoint := [
  ⟨3928438,4185275⟩,
  ⟨3928294,4185139⟩,
  ⟨3928151,4185004⟩,
  ⟨3928008,4184869⟩,
  ⟨3927865,4184734⟩,
  ⟨3927722,4184599⟩,
  ⟨3927579,4184464⟩,
  ⟨3927436,4184329⟩,
  ⟨3927294,4184194⟩,
  ⟨3927151,4184059⟩,
  ⟨3927008,4183924⟩,
  ⟨3926865,4183790⟩,
  ⟨3926723,4183655⟩,
  ⟨3926580,4183520⟩,
  ⟨3926437,4183385⟩,
  ⟨3926295,4183251⟩,
  ⟨3926152,4183116⟩,
  ⟨3926010,4182981⟩,
  ⟨3925867,4182847⟩,
  ⟨3925725,4182712⟩,
  ⟨3925582,4182578⟩,
  ⟨3925440,4182443⟩,
  ⟨3925298,4182309⟩,
  ⟨3925155,4182174⟩,
  ⟨3925013,4182040⟩,
  ⟨3924871,4181906⟩,
  ⟨3924729,4181771⟩,
  ⟨3924587,4181637⟩,
  ⟨3924444,4181503⟩,
  ⟨3924302,4181369⟩,
  ⟨3924160,4181235⟩,
  ⟨3924018,4181101⟩
]

theorem screenA142000Block03360_03392 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03360 screenA142000Boundary03392 screenA142000Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 3360 screenA142000Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows03392_03424 : List CellEndpoint := [
  ⟨3923876,4180967⟩,
  ⟨3923734,4180832⟩,
  ⟨3923593,4180698⟩,
  ⟨3923451,4180565⟩,
  ⟨3923309,4180431⟩,
  ⟨3923167,4180297⟩,
  ⟨3923025,4180163⟩,
  ⟨3922884,4180029⟩,
  ⟨3922742,4179895⟩,
  ⟨3922600,4179761⟩,
  ⟨3922459,4179628⟩,
  ⟨3922317,4179494⟩,
  ⟨3922176,4179360⟩,
  ⟨3922034,4179227⟩,
  ⟨3921893,4179093⟩,
  ⟨3921752,4178960⟩,
  ⟨3921610,4178826⟩,
  ⟨3921469,4178693⟩,
  ⟨3921328,4178559⟩,
  ⟨3921186,4178426⟩,
  ⟨3921045,4178293⟩,
  ⟨3920904,4178159⟩,
  ⟨3920763,4178026⟩,
  ⟨3920622,4177893⟩,
  ⟨3920481,4177759⟩,
  ⟨3920340,4177626⟩,
  ⟨3920199,4177493⟩,
  ⟨3920058,4177360⟩,
  ⟨3919917,4177227⟩,
  ⟨3919776,4177094⟩,
  ⟨3919635,4176961⟩,
  ⟨3919494,4176828⟩
]

theorem screenA142000Block03392_03424 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03392 screenA142000Boundary03424 screenA142000Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 3392 screenA142000Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows03424_03456 : List CellEndpoint := [
  ⟨3919353,4176695⟩,
  ⟨3919213,4176562⟩,
  ⟨3919072,4176429⟩,
  ⟨3918931,4176296⟩,
  ⟨3918791,4176163⟩,
  ⟨3918650,4176031⟩,
  ⟨3918510,4175898⟩,
  ⟨3918369,4175765⟩,
  ⟨3918229,4175633⟩,
  ⟨3918088,4175500⟩,
  ⟨3917948,4175367⟩,
  ⟨3917807,4175235⟩,
  ⟨3917667,4175102⟩,
  ⟨3917527,4174970⟩,
  ⟨3917386,4174837⟩,
  ⟨3917246,4174705⟩,
  ⟨3917106,4174573⟩,
  ⟨3916966,4174440⟩,
  ⟨3916826,4174308⟩,
  ⟨3916686,4174176⟩,
  ⟨3916546,4174043⟩,
  ⟨3916406,4173911⟩,
  ⟨3916266,4173779⟩,
  ⟨3916126,4173647⟩,
  ⟨3915986,4173515⟩,
  ⟨3915846,4173383⟩,
  ⟨3915706,4173251⟩,
  ⟨3915566,4173119⟩,
  ⟨3915426,4172987⟩,
  ⟨3915287,4172855⟩,
  ⟨3915147,4172723⟩,
  ⟨3915007,4172591⟩
]

theorem screenA142000Block03424_03456 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03424 screenA142000Boundary03456 screenA142000Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 3424 screenA142000Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows03456_03488 : List CellEndpoint := [
  ⟨3914868,4172459⟩,
  ⟨3914728,4172327⟩,
  ⟨3914589,4172196⟩,
  ⟨3914449,4172064⟩,
  ⟨3914310,4171932⟩,
  ⟨3914170,4171800⟩,
  ⟨3914031,4171669⟩,
  ⟨3913891,4171537⟩,
  ⟨3913752,4171406⟩,
  ⟨3913613,4171274⟩,
  ⟨3913474,4171143⟩,
  ⟨3913334,4171011⟩,
  ⟨3913195,4170880⟩,
  ⟨3913056,4170748⟩,
  ⟨3912917,4170617⟩,
  ⟨3912778,4170486⟩,
  ⟨3912639,4170354⟩,
  ⟨3912500,4170223⟩,
  ⟨3912361,4170092⟩,
  ⟨3912222,4169961⟩,
  ⟨3912083,4169830⟩,
  ⟨3911944,4169699⟩,
  ⟨3911805,4169567⟩,
  ⟨3911667,4169436⟩,
  ⟨3911528,4169305⟩,
  ⟨3911389,4169174⟩,
  ⟨3911250,4169044⟩,
  ⟨3911112,4168913⟩,
  ⟨3910973,4168782⟩,
  ⟨3910834,4168651⟩,
  ⟨3910696,4168520⟩,
  ⟨3910557,4168389⟩
]

theorem screenA142000Block03456_03488 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03456 screenA142000Boundary03488 screenA142000Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 3456 screenA142000Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows03488_03520 : List CellEndpoint := [
  ⟨3910419,4168259⟩,
  ⟨3910281,4168128⟩,
  ⟨3910142,4167997⟩,
  ⟨3910004,4167867⟩,
  ⟨3909865,4167736⟩,
  ⟨3909727,4167605⟩,
  ⟨3909589,4167475⟩,
  ⟨3909451,4167344⟩,
  ⟨3909312,4167214⟩,
  ⟨3909174,4167083⟩,
  ⟨3909036,4166953⟩,
  ⟨3908898,4166823⟩,
  ⟨3908760,4166692⟩,
  ⟨3908622,4166562⟩,
  ⟨3908484,4166432⟩,
  ⟨3908346,4166301⟩,
  ⟨3908208,4166171⟩,
  ⟨3908070,4166041⟩,
  ⟨3907932,4165911⟩,
  ⟨3907795,4165781⟩,
  ⟨3907657,4165651⟩,
  ⟨3907519,4165521⟩,
  ⟨3907381,4165391⟩,
  ⟨3907244,4165261⟩,
  ⟨3907106,4165131⟩,
  ⟨3906968,4165001⟩,
  ⟨3906831,4164871⟩,
  ⟨3906693,4164741⟩,
  ⟨3906556,4164611⟩,
  ⟨3906418,4164482⟩,
  ⟨3906281,4164352⟩,
  ⟨3906144,4164222⟩
]

theorem screenA142000Block03488_03520 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03488 screenA142000Boundary03520 screenA142000Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 3488 screenA142000Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows03520_03552 : List CellEndpoint := [
  ⟨3906006,4164093⟩,
  ⟨3905869,4163963⟩,
  ⟨3905732,4163833⟩,
  ⟨3905594,4163704⟩,
  ⟨3905457,4163574⟩,
  ⟨3905320,4163445⟩,
  ⟨3905183,4163315⟩,
  ⟨3905046,4163186⟩,
  ⟨3904909,4163056⟩,
  ⟨3904772,4162927⟩,
  ⟨3904635,4162798⟩,
  ⟨3904498,4162668⟩,
  ⟨3904361,4162539⟩,
  ⟨3904224,4162410⟩,
  ⟨3904087,4162281⟩,
  ⟨3903950,4162151⟩,
  ⟨3903813,4162022⟩,
  ⟨3903676,4161893⟩,
  ⟨3903540,4161764⟩,
  ⟨3903403,4161635⟩,
  ⟨3903266,4161506⟩,
  ⟨3903130,4161377⟩,
  ⟨3902993,4161248⟩,
  ⟨3902857,4161119⟩,
  ⟨3902720,4160990⟩,
  ⟨3902584,4160861⟩,
  ⟨3902447,4160733⟩,
  ⟨3902311,4160604⟩,
  ⟨3902174,4160475⟩,
  ⟨3902038,4160346⟩,
  ⟨3901902,4160218⟩,
  ⟨3901765,4160089⟩
]

theorem screenA142000Block03520_03552 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03520 screenA142000Boundary03552 screenA142000Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 3520 screenA142000Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows03552_03584 : List CellEndpoint := [
  ⟨3901629,4159960⟩,
  ⟨3901493,4159832⟩,
  ⟨3901357,4159703⟩,
  ⟨3901220,4159575⟩,
  ⟨3901084,4159446⟩,
  ⟨3900948,4159318⟩,
  ⟨3900812,4159189⟩,
  ⟨3900676,4159061⟩,
  ⟨3900540,4158933⟩,
  ⟨3900404,4158804⟩,
  ⟨3900268,4158676⟩,
  ⟨3900132,4158548⟩,
  ⟨3899997,4158420⟩,
  ⟨3899861,4158291⟩,
  ⟨3899725,4158163⟩,
  ⟨3899589,4158035⟩,
  ⟨3899453,4157907⟩,
  ⟨3899318,4157779⟩,
  ⟨3899182,4157651⟩,
  ⟨3899047,4157523⟩,
  ⟨3898911,4157395⟩,
  ⟨3898775,4157267⟩,
  ⟨3898640,4157139⟩,
  ⟨3898504,4157011⟩,
  ⟨3898369,4156883⟩,
  ⟨3898234,4156756⟩,
  ⟨3898098,4156628⟩,
  ⟨3897963,4156500⟩,
  ⟨3897828,4156372⟩,
  ⟨3897692,4156245⟩,
  ⟨3897557,4156117⟩,
  ⟨3897422,4155989⟩
]

theorem screenA142000Block03552_03584 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03552 screenA142000Boundary03584 screenA142000Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 3552 screenA142000Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows03072_03136 : List CellEndpoint := screenA142000Rows03072_03104++screenA142000Rows03104_03136
theorem screenA142000Block03072_03136 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03072 screenA142000Boundary03136 screenA142000Rows03072_03136 :=
  screenA142000Block03072_03104.append screenA142000Block03104_03136

def screenA142000Rows03136_03200 : List CellEndpoint := screenA142000Rows03136_03168++screenA142000Rows03168_03200
theorem screenA142000Block03136_03200 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03136 screenA142000Boundary03200 screenA142000Rows03136_03200 :=
  screenA142000Block03136_03168.append screenA142000Block03168_03200

def screenA142000Rows03072_03200 : List CellEndpoint := screenA142000Rows03072_03136++screenA142000Rows03136_03200
theorem screenA142000Block03072_03200 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03072 screenA142000Boundary03200 screenA142000Rows03072_03200 :=
  screenA142000Block03072_03136.append screenA142000Block03136_03200

def screenA142000Rows03200_03264 : List CellEndpoint := screenA142000Rows03200_03232++screenA142000Rows03232_03264
theorem screenA142000Block03200_03264 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03200 screenA142000Boundary03264 screenA142000Rows03200_03264 :=
  screenA142000Block03200_03232.append screenA142000Block03232_03264

def screenA142000Rows03264_03328 : List CellEndpoint := screenA142000Rows03264_03296++screenA142000Rows03296_03328
theorem screenA142000Block03264_03328 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03264 screenA142000Boundary03328 screenA142000Rows03264_03328 :=
  screenA142000Block03264_03296.append screenA142000Block03296_03328

def screenA142000Rows03200_03328 : List CellEndpoint := screenA142000Rows03200_03264++screenA142000Rows03264_03328
theorem screenA142000Block03200_03328 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03200 screenA142000Boundary03328 screenA142000Rows03200_03328 :=
  screenA142000Block03200_03264.append screenA142000Block03264_03328

def screenA142000Rows03072_03328 : List CellEndpoint := screenA142000Rows03072_03200++screenA142000Rows03200_03328
theorem screenA142000Block03072_03328 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03072 screenA142000Boundary03328 screenA142000Rows03072_03328 :=
  screenA142000Block03072_03200.append screenA142000Block03200_03328

def screenA142000Rows03328_03392 : List CellEndpoint := screenA142000Rows03328_03360++screenA142000Rows03360_03392
theorem screenA142000Block03328_03392 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03328 screenA142000Boundary03392 screenA142000Rows03328_03392 :=
  screenA142000Block03328_03360.append screenA142000Block03360_03392

def screenA142000Rows03392_03456 : List CellEndpoint := screenA142000Rows03392_03424++screenA142000Rows03424_03456
theorem screenA142000Block03392_03456 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03392 screenA142000Boundary03456 screenA142000Rows03392_03456 :=
  screenA142000Block03392_03424.append screenA142000Block03424_03456

def screenA142000Rows03328_03456 : List CellEndpoint := screenA142000Rows03328_03392++screenA142000Rows03392_03456
theorem screenA142000Block03328_03456 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03328 screenA142000Boundary03456 screenA142000Rows03328_03456 :=
  screenA142000Block03328_03392.append screenA142000Block03392_03456

def screenA142000Rows03456_03520 : List CellEndpoint := screenA142000Rows03456_03488++screenA142000Rows03488_03520
theorem screenA142000Block03456_03520 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03456 screenA142000Boundary03520 screenA142000Rows03456_03520 :=
  screenA142000Block03456_03488.append screenA142000Block03488_03520

def screenA142000Rows03520_03584 : List CellEndpoint := screenA142000Rows03520_03552++screenA142000Rows03552_03584
theorem screenA142000Block03520_03584 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03520 screenA142000Boundary03584 screenA142000Rows03520_03584 :=
  screenA142000Block03520_03552.append screenA142000Block03552_03584

def screenA142000Rows03456_03584 : List CellEndpoint := screenA142000Rows03456_03520++screenA142000Rows03520_03584
theorem screenA142000Block03456_03584 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03456 screenA142000Boundary03584 screenA142000Rows03456_03584 :=
  screenA142000Block03456_03520.append screenA142000Block03520_03584

def screenA142000Rows03328_03584 : List CellEndpoint := screenA142000Rows03328_03456++screenA142000Rows03456_03584
theorem screenA142000Block03328_03584 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03328 screenA142000Boundary03584 screenA142000Rows03328_03584 :=
  screenA142000Block03328_03456.append screenA142000Block03456_03584

def screenA142000Rows03072_03584 : List CellEndpoint := screenA142000Rows03072_03328++screenA142000Rows03328_03584
theorem screenA142000Block03072_03584 : GridCertificateBlock screenA142000Parameters screenA142000Boundary03072 screenA142000Boundary03584 screenA142000Rows03072_03584 :=
  screenA142000Block03072_03328.append screenA142000Block03328_03584

end V8.RealModel.ScreenGrid
