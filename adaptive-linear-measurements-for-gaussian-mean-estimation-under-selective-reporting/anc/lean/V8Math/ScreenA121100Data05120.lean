import V8Math.ScreenA121100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA121100Rows05120_05152 : List CellEndpoint := [
  ⟨3679734,3951190⟩,
  ⟨3679634,3951096⟩,
  ⟨3679535,3951003⟩,
  ⟨3679435,3950909⟩,
  ⟨3679335,3950816⟩,
  ⟨3679236,3950722⟩,
  ⟨3679136,3950629⟩,
  ⟨3679036,3950536⟩,
  ⟨3678937,3950442⟩,
  ⟨3678837,3950349⟩,
  ⟨3678738,3950256⟩,
  ⟨3678638,3950162⟩,
  ⟨3678538,3950069⟩,
  ⟨3678439,3949976⟩,
  ⟨3678339,3949883⟩,
  ⟨3678240,3949789⟩,
  ⟨3678140,3949696⟩,
  ⟨3678041,3949603⟩,
  ⟨3677942,3949510⟩,
  ⟨3677842,3949417⟩,
  ⟨3677743,3949323⟩,
  ⟨3677643,3949230⟩,
  ⟨3677544,3949137⟩,
  ⟨3677445,3949044⟩,
  ⟨3677345,3948951⟩,
  ⟨3677246,3948858⟩,
  ⟨3677147,3948765⟩,
  ⟨3677047,3948672⟩,
  ⟨3676948,3948579⟩,
  ⟨3676849,3948486⟩,
  ⟨3676750,3948393⟩,
  ⟨3676650,3948300⟩
]

theorem screenA121100Block05120_05152 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05120 screenA121100Boundary05152 screenA121100Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 5120 screenA121100Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows05152_05184 : List CellEndpoint := [
  ⟨3676551,3948207⟩,
  ⟨3676452,3948114⟩,
  ⟨3676353,3948021⟩,
  ⟨3676254,3947928⟩,
  ⟨3676155,3947835⟩,
  ⟨3676056,3947742⟩,
  ⟨3675956,3947649⟩,
  ⟨3675857,3947557⟩,
  ⟨3675758,3947464⟩,
  ⟨3675659,3947371⟩,
  ⟨3675560,3947278⟩,
  ⟨3675461,3947185⟩,
  ⟨3675362,3947093⟩,
  ⟨3675263,3947000⟩,
  ⟨3675164,3946907⟩,
  ⟨3675065,3946814⟩,
  ⟨3674966,3946722⟩,
  ⟨3674868,3946629⟩,
  ⟨3674769,3946536⟩,
  ⟨3674670,3946444⟩,
  ⟨3674571,3946351⟩,
  ⟨3674472,3946258⟩,
  ⟨3674373,3946166⟩,
  ⟨3674274,3946073⟩,
  ⟨3674176,3945981⟩,
  ⟨3674077,3945888⟩,
  ⟨3673978,3945795⟩,
  ⟨3673879,3945703⟩,
  ⟨3673781,3945610⟩,
  ⟨3673682,3945518⟩,
  ⟨3673583,3945425⟩,
  ⟨3673484,3945333⟩
]

theorem screenA121100Block05152_05184 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05152 screenA121100Boundary05184 screenA121100Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 5152 screenA121100Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows05184_05216 : List CellEndpoint := [
  ⟨3673386,3945240⟩,
  ⟨3673287,3945148⟩,
  ⟨3673189,3945056⟩,
  ⟨3673090,3944963⟩,
  ⟨3672991,3944871⟩,
  ⟨3672893,3944778⟩,
  ⟨3672794,3944686⟩,
  ⟨3672696,3944594⟩,
  ⟨3672597,3944501⟩,
  ⟨3672499,3944409⟩,
  ⟨3672400,3944317⟩,
  ⟨3672302,3944225⟩,
  ⟨3672203,3944132⟩,
  ⟨3672105,3944040⟩,
  ⟨3672006,3943948⟩,
  ⟨3671908,3943856⟩,
  ⟨3671809,3943763⟩,
  ⟨3671711,3943671⟩,
  ⟨3671613,3943579⟩,
  ⟨3671514,3943487⟩,
  ⟨3671416,3943395⟩,
  ⟨3671318,3943303⟩,
  ⟨3671219,3943211⟩,
  ⟨3671121,3943118⟩,
  ⟨3671023,3943026⟩,
  ⟨3670925,3942934⟩,
  ⟨3670826,3942842⟩,
  ⟨3670728,3942750⟩,
  ⟨3670630,3942658⟩,
  ⟨3670532,3942566⟩,
  ⟨3670433,3942474⟩,
  ⟨3670335,3942382⟩
]

theorem screenA121100Block05184_05216 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05184 screenA121100Boundary05216 screenA121100Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 5184 screenA121100Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows05216_05248 : List CellEndpoint := [
  ⟨3670237,3942290⟩,
  ⟨3670139,3942198⟩,
  ⟨3670041,3942107⟩,
  ⟨3669943,3942015⟩,
  ⟨3669845,3941923⟩,
  ⟨3669747,3941831⟩,
  ⟨3669649,3941739⟩,
  ⟨3669551,3941647⟩,
  ⟨3669453,3941555⟩,
  ⟨3669355,3941464⟩,
  ⟨3669257,3941372⟩,
  ⟨3669159,3941280⟩,
  ⟨3669061,3941188⟩,
  ⟨3668963,3941097⟩,
  ⟨3668865,3941005⟩,
  ⟨3668767,3940913⟩,
  ⟨3668669,3940821⟩,
  ⟨3668571,3940730⟩,
  ⟨3668473,3940638⟩,
  ⟨3668376,3940546⟩,
  ⟨3668278,3940455⟩,
  ⟨3668180,3940363⟩,
  ⟨3668082,3940272⟩,
  ⟨3667984,3940180⟩,
  ⟨3667887,3940088⟩,
  ⟨3667789,3939997⟩,
  ⟨3667691,3939905⟩,
  ⟨3667593,3939814⟩,
  ⟨3667496,3939722⟩,
  ⟨3667398,3939631⟩,
  ⟨3667300,3939539⟩,
  ⟨3667203,3939448⟩
]

theorem screenA121100Block05216_05248 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05216 screenA121100Boundary05248 screenA121100Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 5216 screenA121100Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows05248_05280 : List CellEndpoint := [
  ⟨3667105,3939356⟩,
  ⟨3667008,3939265⟩,
  ⟨3666910,3939174⟩,
  ⟨3666812,3939082⟩,
  ⟨3666715,3938991⟩,
  ⟨3666617,3938899⟩,
  ⟨3666520,3938808⟩,
  ⟨3666422,3938717⟩,
  ⟨3666325,3938625⟩,
  ⟨3666227,3938534⟩,
  ⟨3666130,3938443⟩,
  ⟨3666032,3938352⟩,
  ⟨3665935,3938260⟩,
  ⟨3665838,3938169⟩,
  ⟨3665740,3938078⟩,
  ⟨3665643,3937987⟩,
  ⟨3665545,3937895⟩,
  ⟨3665448,3937804⟩,
  ⟨3665351,3937713⟩,
  ⟨3665253,3937622⟩,
  ⟨3665156,3937531⟩,
  ⟨3665059,3937440⟩,
  ⟨3664962,3937349⟩,
  ⟨3664864,3937257⟩,
  ⟨3664767,3937166⟩,
  ⟨3664670,3937075⟩,
  ⟨3664573,3936984⟩,
  ⟨3664476,3936893⟩,
  ⟨3664378,3936802⟩,
  ⟨3664281,3936711⟩,
  ⟨3664184,3936620⟩,
  ⟨3664087,3936529⟩
]

theorem screenA121100Block05248_05280 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05248 screenA121100Boundary05280 screenA121100Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 5248 screenA121100Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows05280_05312 : List CellEndpoint := [
  ⟨3663990,3936438⟩,
  ⟨3663893,3936347⟩,
  ⟨3663796,3936256⟩,
  ⟨3663699,3936166⟩,
  ⟨3663602,3936075⟩,
  ⟨3663504,3935984⟩,
  ⟨3663407,3935893⟩,
  ⟨3663310,3935802⟩,
  ⟨3663214,3935711⟩,
  ⟨3663117,3935620⟩,
  ⟨3663020,3935530⟩,
  ⟨3662923,3935439⟩,
  ⟨3662826,3935348⟩,
  ⟨3662729,3935257⟩,
  ⟨3662632,3935167⟩,
  ⟨3662535,3935076⟩,
  ⟨3662438,3934985⟩,
  ⟨3662341,3934894⟩,
  ⟨3662245,3934804⟩,
  ⟨3662148,3934713⟩,
  ⟨3662051,3934623⟩,
  ⟨3661954,3934532⟩,
  ⟨3661857,3934441⟩,
  ⟨3661761,3934351⟩,
  ⟨3661664,3934260⟩,
  ⟨3661567,3934169⟩,
  ⟨3661471,3934079⟩,
  ⟨3661374,3933988⟩,
  ⟨3661277,3933898⟩,
  ⟨3661181,3933807⟩,
  ⟨3661084,3933717⟩,
  ⟨3660987,3933626⟩
]

theorem screenA121100Block05280_05312 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05280 screenA121100Boundary05312 screenA121100Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 5280 screenA121100Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows05312_05344 : List CellEndpoint := [
  ⟨3660891,3933536⟩,
  ⟨3660794,3933445⟩,
  ⟨3660698,3933355⟩,
  ⟨3660601,3933265⟩,
  ⟨3660504,3933174⟩,
  ⟨3660408,3933084⟩,
  ⟨3660311,3932993⟩,
  ⟨3660215,3932903⟩,
  ⟨3660118,3932813⟩,
  ⟨3660022,3932722⟩,
  ⟨3659926,3932632⟩,
  ⟨3659829,3932542⟩,
  ⟨3659733,3932452⟩,
  ⟨3659636,3932361⟩,
  ⟨3659540,3932271⟩,
  ⟨3659444,3932181⟩,
  ⟨3659347,3932091⟩,
  ⟨3659251,3932000⟩,
  ⟨3659155,3931910⟩,
  ⟨3659058,3931820⟩,
  ⟨3658962,3931730⟩,
  ⟨3658866,3931640⟩,
  ⟨3658769,3931550⟩,
  ⟨3658673,3931459⟩,
  ⟨3658577,3931369⟩,
  ⟨3658481,3931279⟩,
  ⟨3658385,3931189⟩,
  ⟨3658288,3931099⟩,
  ⟨3658192,3931009⟩,
  ⟨3658096,3930919⟩,
  ⟨3658000,3930829⟩,
  ⟨3657904,3930739⟩
]

theorem screenA121100Block05312_05344 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05312 screenA121100Boundary05344 screenA121100Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 5312 screenA121100Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows05344_05376 : List CellEndpoint := [
  ⟨3657808,3930649⟩,
  ⟨3657712,3930559⟩,
  ⟨3657616,3930469⟩,
  ⟨3657520,3930379⟩,
  ⟨3657424,3930289⟩,
  ⟨3657327,3930199⟩,
  ⟨3657231,3930109⟩,
  ⟨3657135,3930020⟩,
  ⟨3657039,3929930⟩,
  ⟨3656944,3929840⟩,
  ⟨3656848,3929750⟩,
  ⟨3656752,3929660⟩,
  ⟨3656656,3929570⟩,
  ⟨3656560,3929481⟩,
  ⟨3656464,3929391⟩,
  ⟨3656368,3929301⟩,
  ⟨3656272,3929211⟩,
  ⟨3656176,3929122⟩,
  ⟨3656081,3929032⟩,
  ⟨3655985,3928942⟩,
  ⟨3655889,3928853⟩,
  ⟨3655793,3928763⟩,
  ⟨3655697,3928673⟩,
  ⟨3655602,3928584⟩,
  ⟨3655506,3928494⟩,
  ⟨3655410,3928404⟩,
  ⟨3655315,3928315⟩,
  ⟨3655219,3928225⟩,
  ⟨3655123,3928136⟩,
  ⟨3655028,3928046⟩,
  ⟨3654932,3927957⟩,
  ⟨3654836,3927867⟩
]

theorem screenA121100Block05344_05376 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05344 screenA121100Boundary05376 screenA121100Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 5344 screenA121100Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows05376_05408 : List CellEndpoint := [
  ⟨3654741,3927778⟩,
  ⟨3654645,3927688⟩,
  ⟨3654550,3927599⟩,
  ⟨3654454,3927509⟩,
  ⟨3654358,3927420⟩,
  ⟨3654263,3927330⟩,
  ⟨3654167,3927241⟩,
  ⟨3654072,3927151⟩,
  ⟨3653976,3927062⟩,
  ⟨3653881,3926973⟩,
  ⟨3653785,3926883⟩,
  ⟨3653690,3926794⟩,
  ⟨3653595,3926705⟩,
  ⟨3653499,3926615⟩,
  ⟨3653404,3926526⟩,
  ⟨3653308,3926437⟩,
  ⟨3653213,3926347⟩,
  ⟨3653118,3926258⟩,
  ⟨3653022,3926169⟩,
  ⟨3652927,3926080⟩,
  ⟨3652832,3925991⟩,
  ⟨3652737,3925901⟩,
  ⟨3652641,3925812⟩,
  ⟨3652546,3925723⟩,
  ⟨3652451,3925634⟩,
  ⟨3652356,3925545⟩,
  ⟨3652260,3925456⟩,
  ⟨3652165,3925366⟩,
  ⟨3652070,3925277⟩,
  ⟨3651975,3925188⟩,
  ⟨3651880,3925099⟩,
  ⟨3651785,3925010⟩
]

theorem screenA121100Block05376_05408 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05376 screenA121100Boundary05408 screenA121100Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 5376 screenA121100Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows05408_05440 : List CellEndpoint := [
  ⟨3651689,3924921⟩,
  ⟨3651594,3924832⟩,
  ⟨3651499,3924743⟩,
  ⟨3651404,3924654⟩,
  ⟨3651309,3924565⟩,
  ⟨3651214,3924476⟩,
  ⟨3651119,3924387⟩,
  ⟨3651024,3924298⟩,
  ⟨3650929,3924209⟩,
  ⟨3650834,3924120⟩,
  ⟨3650739,3924032⟩,
  ⟨3650644,3923943⟩,
  ⟨3650549,3923854⟩,
  ⟨3650454,3923765⟩,
  ⟨3650359,3923676⟩,
  ⟨3650264,3923587⟩,
  ⟨3650170,3923499⟩,
  ⟨3650075,3923410⟩,
  ⟨3649980,3923321⟩,
  ⟨3649885,3923232⟩,
  ⟨3649790,3923144⟩,
  ⟨3649695,3923055⟩,
  ⟨3649601,3922966⟩,
  ⟨3649506,3922877⟩,
  ⟨3649411,3922789⟩,
  ⟨3649316,3922700⟩,
  ⟨3649222,3922611⟩,
  ⟨3649127,3922523⟩,
  ⟨3649032,3922434⟩,
  ⟨3648938,3922346⟩,
  ⟨3648843,3922257⟩,
  ⟨3648748,3922168⟩
]

theorem screenA121100Block05408_05440 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05408 screenA121100Boundary05440 screenA121100Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 5408 screenA121100Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows05440_05472 : List CellEndpoint := [
  ⟨3648654,3922080⟩,
  ⟨3648559,3921991⟩,
  ⟨3648464,3921903⟩,
  ⟨3648370,3921814⟩,
  ⟨3648275,3921726⟩,
  ⟨3648181,3921637⟩,
  ⟨3648086,3921549⟩,
  ⟨3647992,3921460⟩,
  ⟨3647897,3921372⟩,
  ⟨3647803,3921283⟩,
  ⟨3647708,3921195⟩,
  ⟨3647614,3921106⟩,
  ⟨3647519,3921018⟩,
  ⟨3647425,3920930⟩,
  ⟨3647330,3920841⟩,
  ⟨3647236,3920753⟩,
  ⟨3647142,3920665⟩,
  ⟨3647047,3920576⟩,
  ⟨3646953,3920488⟩,
  ⟨3646858,3920400⟩,
  ⟨3646764,3920311⟩,
  ⟨3646670,3920223⟩,
  ⟨3646576,3920135⟩,
  ⟨3646481,3920047⟩,
  ⟨3646387,3919958⟩,
  ⟨3646293,3919870⟩,
  ⟨3646198,3919782⟩,
  ⟨3646104,3919694⟩,
  ⟨3646010,3919606⟩,
  ⟨3645916,3919518⟩,
  ⟨3645822,3919429⟩,
  ⟨3645727,3919341⟩
]

theorem screenA121100Block05440_05472 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05440 screenA121100Boundary05472 screenA121100Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 5440 screenA121100Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows05472_05504 : List CellEndpoint := [
  ⟨3645633,3919253⟩,
  ⟨3645539,3919165⟩,
  ⟨3645445,3919077⟩,
  ⟨3645351,3918989⟩,
  ⟨3645257,3918901⟩,
  ⟨3645163,3918813⟩,
  ⟨3645069,3918725⟩,
  ⟨3644975,3918637⟩,
  ⟨3644881,3918549⟩,
  ⟨3644787,3918461⟩,
  ⟨3644693,3918373⟩,
  ⟨3644599,3918285⟩,
  ⟨3644505,3918197⟩,
  ⟨3644411,3918109⟩,
  ⟨3644317,3918021⟩,
  ⟨3644223,3917933⟩,
  ⟨3644129,3917845⟩,
  ⟨3644035,3917758⟩,
  ⟨3643941,3917670⟩,
  ⟨3643847,3917582⟩,
  ⟨3643753,3917494⟩,
  ⟨3643660,3917406⟩,
  ⟨3643566,3917318⟩,
  ⟨3643472,3917231⟩,
  ⟨3643378,3917143⟩,
  ⟨3643284,3917055⟩,
  ⟨3643191,3916967⟩,
  ⟨3643097,3916880⟩,
  ⟨3643003,3916792⟩,
  ⟨3642909,3916704⟩,
  ⟨3642816,3916617⟩,
  ⟨3642722,3916529⟩
]

theorem screenA121100Block05472_05504 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05472 screenA121100Boundary05504 screenA121100Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 5472 screenA121100Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows05504_05536 : List CellEndpoint := [
  ⟨3642628,3916441⟩,
  ⟨3642535,3916354⟩,
  ⟨3642441,3916266⟩,
  ⟨3642347,3916178⟩,
  ⟨3642254,3916091⟩,
  ⟨3642160,3916003⟩,
  ⟨3642066,3915916⟩,
  ⟨3641973,3915828⟩,
  ⟨3641879,3915741⟩,
  ⟨3641786,3915653⟩,
  ⟨3641692,3915566⟩,
  ⟨3641599,3915478⟩,
  ⟨3641505,3915391⟩,
  ⟨3641412,3915303⟩,
  ⟨3641318,3915216⟩,
  ⟨3641225,3915128⟩,
  ⟨3641131,3915041⟩,
  ⟨3641038,3914953⟩,
  ⟨3640944,3914866⟩,
  ⟨3640851,3914779⟩,
  ⟨3640758,3914691⟩,
  ⟨3640664,3914604⟩,
  ⟨3640571,3914517⟩,
  ⟨3640478,3914429⟩,
  ⟨3640384,3914342⟩,
  ⟨3640291,3914255⟩,
  ⟨3640198,3914167⟩,
  ⟨3640104,3914080⟩,
  ⟨3640011,3913993⟩,
  ⟨3639918,3913906⟩,
  ⟨3639825,3913818⟩,
  ⟨3639731,3913731⟩
]

theorem screenA121100Block05504_05536 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05504 screenA121100Boundary05536 screenA121100Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 5504 screenA121100Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows05536_05568 : List CellEndpoint := [
  ⟨3639638,3913644⟩,
  ⟨3639545,3913557⟩,
  ⟨3639452,3913470⟩,
  ⟨3639359,3913382⟩,
  ⟨3639265,3913295⟩,
  ⟨3639172,3913208⟩,
  ⟨3639079,3913121⟩,
  ⟨3638986,3913034⟩,
  ⟨3638893,3912947⟩,
  ⟨3638800,3912860⟩,
  ⟨3638707,3912773⟩,
  ⟨3638614,3912686⟩,
  ⟨3638521,3912599⟩,
  ⟨3638428,3912512⟩,
  ⟨3638335,3912425⟩,
  ⟨3638242,3912338⟩,
  ⟨3638149,3912251⟩,
  ⟨3638056,3912164⟩,
  ⟨3637963,3912077⟩,
  ⟨3637870,3911990⟩,
  ⟨3637777,3911903⟩,
  ⟨3637684,3911816⟩,
  ⟨3637591,3911729⟩,
  ⟨3637498,3911642⟩,
  ⟨3637405,3911555⟩,
  ⟨3637312,3911469⟩,
  ⟨3637220,3911382⟩,
  ⟨3637127,3911295⟩,
  ⟨3637034,3911208⟩,
  ⟨3636941,3911121⟩,
  ⟨3636848,3911034⟩,
  ⟨3636756,3910948⟩
]

theorem screenA121100Block05536_05568 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05536 screenA121100Boundary05568 screenA121100Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 5536 screenA121100Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows05568_05600 : List CellEndpoint := [
  ⟨3636663,3910861⟩,
  ⟨3636570,3910774⟩,
  ⟨3636477,3910687⟩,
  ⟨3636385,3910601⟩,
  ⟨3636292,3910514⟩,
  ⟨3636199,3910427⟩,
  ⟨3636107,3910341⟩,
  ⟨3636014,3910254⟩,
  ⟨3635921,3910167⟩,
  ⟨3635829,3910081⟩,
  ⟨3635736,3909994⟩,
  ⟨3635644,3909908⟩,
  ⟨3635551,3909821⟩,
  ⟨3635458,3909734⟩,
  ⟨3635366,3909648⟩,
  ⟨3635273,3909561⟩,
  ⟨3635181,3909475⟩,
  ⟨3635088,3909388⟩,
  ⟨3634996,3909302⟩,
  ⟨3634903,3909215⟩,
  ⟨3634811,3909129⟩,
  ⟨3634718,3909042⟩,
  ⟨3634626,3908956⟩,
  ⟨3634534,3908869⟩,
  ⟨3634441,3908783⟩,
  ⟨3634349,3908697⟩,
  ⟨3634256,3908610⟩,
  ⟨3634164,3908524⟩,
  ⟨3634072,3908437⟩,
  ⟨3633979,3908351⟩,
  ⟨3633887,3908265⟩,
  ⟨3633795,3908178⟩
]

theorem screenA121100Block05568_05600 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05568 screenA121100Boundary05600 screenA121100Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 5568 screenA121100Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows05600_05632 : List CellEndpoint := [
  ⟨3633702,3908092⟩,
  ⟨3633610,3908006⟩,
  ⟨3633518,3907919⟩,
  ⟨3633426,3907833⟩,
  ⟨3633333,3907747⟩,
  ⟨3633241,3907661⟩,
  ⟨3633149,3907574⟩,
  ⟨3633057,3907488⟩,
  ⟨3632965,3907402⟩,
  ⟨3632872,3907316⟩,
  ⟨3632780,3907230⟩,
  ⟨3632688,3907144⟩,
  ⟨3632596,3907057⟩,
  ⟨3632504,3906971⟩,
  ⟨3632412,3906885⟩,
  ⟨3632320,3906799⟩,
  ⟨3632228,3906713⟩,
  ⟨3632136,3906627⟩,
  ⟨3632043,3906541⟩,
  ⟨3631951,3906455⟩,
  ⟨3631859,3906369⟩,
  ⟨3631767,3906283⟩,
  ⟨3631675,3906197⟩,
  ⟨3631583,3906111⟩,
  ⟨3631492,3906025⟩,
  ⟨3631400,3905939⟩,
  ⟨3631308,3905853⟩,
  ⟨3631216,3905767⟩,
  ⟨3631124,3905681⟩,
  ⟨3631032,3905595⟩,
  ⟨3630940,3905509⟩,
  ⟨3630848,3905423⟩
]

theorem screenA121100Block05600_05632 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05600 screenA121100Boundary05632 screenA121100Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 5600 screenA121100Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows05120_05184 : List CellEndpoint := screenA121100Rows05120_05152++screenA121100Rows05152_05184
theorem screenA121100Block05120_05184 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05120 screenA121100Boundary05184 screenA121100Rows05120_05184 :=
  screenA121100Block05120_05152.append screenA121100Block05152_05184

def screenA121100Rows05184_05248 : List CellEndpoint := screenA121100Rows05184_05216++screenA121100Rows05216_05248
theorem screenA121100Block05184_05248 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05184 screenA121100Boundary05248 screenA121100Rows05184_05248 :=
  screenA121100Block05184_05216.append screenA121100Block05216_05248

def screenA121100Rows05120_05248 : List CellEndpoint := screenA121100Rows05120_05184++screenA121100Rows05184_05248
theorem screenA121100Block05120_05248 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05120 screenA121100Boundary05248 screenA121100Rows05120_05248 :=
  screenA121100Block05120_05184.append screenA121100Block05184_05248

def screenA121100Rows05248_05312 : List CellEndpoint := screenA121100Rows05248_05280++screenA121100Rows05280_05312
theorem screenA121100Block05248_05312 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05248 screenA121100Boundary05312 screenA121100Rows05248_05312 :=
  screenA121100Block05248_05280.append screenA121100Block05280_05312

def screenA121100Rows05312_05376 : List CellEndpoint := screenA121100Rows05312_05344++screenA121100Rows05344_05376
theorem screenA121100Block05312_05376 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05312 screenA121100Boundary05376 screenA121100Rows05312_05376 :=
  screenA121100Block05312_05344.append screenA121100Block05344_05376

def screenA121100Rows05248_05376 : List CellEndpoint := screenA121100Rows05248_05312++screenA121100Rows05312_05376
theorem screenA121100Block05248_05376 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05248 screenA121100Boundary05376 screenA121100Rows05248_05376 :=
  screenA121100Block05248_05312.append screenA121100Block05312_05376

def screenA121100Rows05120_05376 : List CellEndpoint := screenA121100Rows05120_05248++screenA121100Rows05248_05376
theorem screenA121100Block05120_05376 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05120 screenA121100Boundary05376 screenA121100Rows05120_05376 :=
  screenA121100Block05120_05248.append screenA121100Block05248_05376

def screenA121100Rows05376_05440 : List CellEndpoint := screenA121100Rows05376_05408++screenA121100Rows05408_05440
theorem screenA121100Block05376_05440 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05376 screenA121100Boundary05440 screenA121100Rows05376_05440 :=
  screenA121100Block05376_05408.append screenA121100Block05408_05440

def screenA121100Rows05440_05504 : List CellEndpoint := screenA121100Rows05440_05472++screenA121100Rows05472_05504
theorem screenA121100Block05440_05504 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05440 screenA121100Boundary05504 screenA121100Rows05440_05504 :=
  screenA121100Block05440_05472.append screenA121100Block05472_05504

def screenA121100Rows05376_05504 : List CellEndpoint := screenA121100Rows05376_05440++screenA121100Rows05440_05504
theorem screenA121100Block05376_05504 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05376 screenA121100Boundary05504 screenA121100Rows05376_05504 :=
  screenA121100Block05376_05440.append screenA121100Block05440_05504

def screenA121100Rows05504_05568 : List CellEndpoint := screenA121100Rows05504_05536++screenA121100Rows05536_05568
theorem screenA121100Block05504_05568 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05504 screenA121100Boundary05568 screenA121100Rows05504_05568 :=
  screenA121100Block05504_05536.append screenA121100Block05536_05568

def screenA121100Rows05568_05632 : List CellEndpoint := screenA121100Rows05568_05600++screenA121100Rows05600_05632
theorem screenA121100Block05568_05632 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05568 screenA121100Boundary05632 screenA121100Rows05568_05632 :=
  screenA121100Block05568_05600.append screenA121100Block05600_05632

def screenA121100Rows05504_05632 : List CellEndpoint := screenA121100Rows05504_05568++screenA121100Rows05568_05632
theorem screenA121100Block05504_05632 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05504 screenA121100Boundary05632 screenA121100Rows05504_05632 :=
  screenA121100Block05504_05568.append screenA121100Block05568_05632

def screenA121100Rows05376_05632 : List CellEndpoint := screenA121100Rows05376_05504++screenA121100Rows05504_05632
theorem screenA121100Block05376_05632 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05376 screenA121100Boundary05632 screenA121100Rows05376_05632 :=
  screenA121100Block05376_05504.append screenA121100Block05504_05632

def screenA121100Rows05120_05632 : List CellEndpoint := screenA121100Rows05120_05376++screenA121100Rows05376_05632
theorem screenA121100Block05120_05632 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05120 screenA121100Boundary05632 screenA121100Rows05120_05632 :=
  screenA121100Block05120_05376.append screenA121100Block05376_05632

end V8.RealModel.ScreenGrid
