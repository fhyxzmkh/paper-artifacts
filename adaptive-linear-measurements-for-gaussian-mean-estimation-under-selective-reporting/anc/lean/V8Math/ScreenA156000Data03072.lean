import V8Math.ScreenA156000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA156000Rows03072_03104 : List CellEndpoint := [
  ⟨3996570,4249677⟩,
  ⟨3996416,4249531⟩,
  ⟨3996261,4249386⟩,
  ⟨3996107,4249240⟩,
  ⟨3995953,4249094⟩,
  ⟨3995800,4248949⟩,
  ⟨3995646,4248803⟩,
  ⟨3995492,4248657⟩,
  ⟨3995338,4248512⟩,
  ⟨3995184,4248366⟩,
  ⟨3995030,4248221⟩,
  ⟨3994877,4248076⟩,
  ⟨3994723,4247930⟩,
  ⟨3994570,4247785⟩,
  ⟨3994416,4247640⟩,
  ⟨3994263,4247494⟩,
  ⟨3994109,4247349⟩,
  ⟨3993956,4247204⟩,
  ⟨3993802,4247059⟩,
  ⟨3993649,4246914⟩,
  ⟨3993496,4246769⟩,
  ⟨3993342,4246624⟩,
  ⟨3993189,4246479⟩,
  ⟨3993036,4246334⟩,
  ⟨3992883,4246189⟩,
  ⟨3992730,4246045⟩,
  ⟨3992577,4245900⟩,
  ⟨3992424,4245755⟩,
  ⟨3992271,4245611⟩,
  ⟨3992118,4245466⟩,
  ⟨3991965,4245321⟩,
  ⟨3991813,4245177⟩
]

theorem screenA156000Block03072_03104 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03072 screenA156000Boundary03104 screenA156000Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 3072 screenA156000Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows03104_03136 : List CellEndpoint := [
  ⟨3991660,4245032⟩,
  ⟨3991507,4244888⟩,
  ⟨3991354,4244743⟩,
  ⟨3991202,4244599⟩,
  ⟨3991049,4244455⟩,
  ⟨3990897,4244310⟩,
  ⟨3990744,4244166⟩,
  ⟨3990592,4244022⟩,
  ⟨3990439,4243878⟩,
  ⟨3990287,4243734⟩,
  ⟨3990135,4243590⟩,
  ⟨3989983,4243446⟩,
  ⟨3989830,4243302⟩,
  ⟨3989678,4243158⟩,
  ⟨3989526,4243014⟩,
  ⟨3989374,4242870⟩,
  ⟨3989222,4242726⟩,
  ⟨3989070,4242582⟩,
  ⟨3988918,4242438⟩,
  ⟨3988766,4242295⟩,
  ⟨3988614,4242151⟩,
  ⟨3988462,4242007⟩,
  ⟨3988310,4241864⟩,
  ⟨3988159,4241720⟩,
  ⟨3988007,4241577⟩,
  ⟨3987855,4241433⟩,
  ⟨3987704,4241290⟩,
  ⟨3987552,4241147⟩,
  ⟨3987401,4241003⟩,
  ⟨3987249,4240860⟩,
  ⟨3987098,4240717⟩,
  ⟨3986946,4240574⟩
]

theorem screenA156000Block03104_03136 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03104 screenA156000Boundary03136 screenA156000Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 3104 screenA156000Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows03136_03168 : List CellEndpoint := [
  ⟨3986795,4240430⟩,
  ⟨3986644,4240287⟩,
  ⟨3986492,4240144⟩,
  ⟨3986341,4240001⟩,
  ⟨3986190,4239858⟩,
  ⟨3986039,4239715⟩,
  ⟨3985888,4239572⟩,
  ⟨3985737,4239429⟩,
  ⟨3985586,4239287⟩,
  ⟨3985435,4239144⟩,
  ⟨3985284,4239001⟩,
  ⟨3985133,4238858⟩,
  ⟨3984982,4238716⟩,
  ⟨3984831,4238573⟩,
  ⟨3984681,4238430⟩,
  ⟨3984530,4238288⟩,
  ⟨3984379,4238145⟩,
  ⟨3984229,4238003⟩,
  ⟨3984078,4237860⟩,
  ⟨3983927,4237718⟩,
  ⟨3983777,4237576⟩,
  ⟨3983626,4237433⟩,
  ⟨3983476,4237291⟩,
  ⟨3983326,4237149⟩,
  ⟨3983175,4237007⟩,
  ⟨3983025,4236865⟩,
  ⟨3982875,4236722⟩,
  ⟨3982725,4236580⟩,
  ⟨3982574,4236438⟩,
  ⟨3982424,4236296⟩,
  ⟨3982274,4236154⟩,
  ⟨3982124,4236013⟩
]

theorem screenA156000Block03136_03168 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03136 screenA156000Boundary03168 screenA156000Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 3136 screenA156000Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows03168_03200 : List CellEndpoint := [
  ⟨3981974,4235871⟩,
  ⟨3981824,4235729⟩,
  ⟨3981674,4235587⟩,
  ⟨3981524,4235445⟩,
  ⟨3981375,4235304⟩,
  ⟨3981225,4235162⟩,
  ⟨3981075,4235020⟩,
  ⟨3980925,4234879⟩,
  ⟨3980776,4234737⟩,
  ⟨3980626,4234596⟩,
  ⟨3980477,4234454⟩,
  ⟨3980327,4234313⟩,
  ⟨3980178,4234172⟩,
  ⟨3980028,4234030⟩,
  ⟨3979879,4233889⟩,
  ⟨3979729,4233748⟩,
  ⟨3979580,4233606⟩,
  ⟨3979431,4233465⟩,
  ⟨3979282,4233324⟩,
  ⟨3979132,4233183⟩,
  ⟨3978983,4233042⟩,
  ⟨3978834,4232901⟩,
  ⟨3978685,4232760⟩,
  ⟨3978536,4232619⟩,
  ⟨3978387,4232478⟩,
  ⟨3978238,4232337⟩,
  ⟨3978089,4232197⟩,
  ⟨3977940,4232056⟩,
  ⟨3977792,4231915⟩,
  ⟨3977643,4231774⟩,
  ⟨3977494,4231634⟩,
  ⟨3977345,4231493⟩
]

theorem screenA156000Block03168_03200 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03168 screenA156000Boundary03200 screenA156000Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 3168 screenA156000Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows03200_03232 : List CellEndpoint := [
  ⟨3977197,4231352⟩,
  ⟨3977048,4231212⟩,
  ⟨3976899,4231071⟩,
  ⟨3976751,4230931⟩,
  ⟨3976602,4230791⟩,
  ⟨3976454,4230650⟩,
  ⟨3976306,4230510⟩,
  ⟨3976157,4230370⟩,
  ⟨3976009,4230229⟩,
  ⟨3975861,4230089⟩,
  ⟨3975712,4229949⟩,
  ⟨3975564,4229809⟩,
  ⟨3975416,4229669⟩,
  ⟨3975268,4229529⟩,
  ⟨3975120,4229389⟩,
  ⟨3974972,4229249⟩,
  ⟨3974824,4229109⟩,
  ⟨3974676,4228969⟩,
  ⟨3974528,4228829⟩,
  ⟨3974380,4228689⟩,
  ⟨3974232,4228549⟩,
  ⟨3974084,4228410⟩,
  ⟨3973937,4228270⟩,
  ⟨3973789,4228130⟩,
  ⟨3973641,4227990⟩,
  ⟨3973494,4227851⟩,
  ⟨3973346,4227711⟩,
  ⟨3973199,4227572⟩,
  ⟨3973051,4227432⟩,
  ⟨3972904,4227293⟩,
  ⟨3972756,4227154⟩,
  ⟨3972609,4227014⟩
]

theorem screenA156000Block03200_03232 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03200 screenA156000Boundary03232 screenA156000Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 3200 screenA156000Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows03232_03264 : List CellEndpoint := [
  ⟨3972462,4226875⟩,
  ⟨3972314,4226736⟩,
  ⟨3972167,4226596⟩,
  ⟨3972020,4226457⟩,
  ⟨3971873,4226318⟩,
  ⟨3971725,4226179⟩,
  ⟨3971578,4226040⟩,
  ⟨3971431,4225901⟩,
  ⟨3971284,4225762⟩,
  ⟨3971137,4225623⟩,
  ⟨3970990,4225484⟩,
  ⟨3970843,4225345⟩,
  ⟨3970697,4225206⟩,
  ⟨3970550,4225067⟩,
  ⟨3970403,4224928⟩,
  ⟨3970256,4224790⟩,
  ⟨3970110,4224651⟩,
  ⟨3969963,4224512⟩,
  ⟨3969816,4224374⟩,
  ⟨3969670,4224235⟩,
  ⟨3969523,4224097⟩,
  ⟨3969377,4223958⟩,
  ⟨3969230,4223820⟩,
  ⟨3969084,4223681⟩,
  ⟨3968938,4223543⟩,
  ⟨3968791,4223404⟩,
  ⟨3968645,4223266⟩,
  ⟨3968499,4223128⟩,
  ⟨3968352,4222990⟩,
  ⟨3968206,4222851⟩,
  ⟨3968060,4222713⟩,
  ⟨3967914,4222575⟩
]

theorem screenA156000Block03232_03264 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03232 screenA156000Boundary03264 screenA156000Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 3232 screenA156000Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows03264_03296 : List CellEndpoint := [
  ⟨3967768,4222437⟩,
  ⟨3967622,4222299⟩,
  ⟨3967476,4222161⟩,
  ⟨3967330,4222023⟩,
  ⟨3967184,4221885⟩,
  ⟨3967038,4221747⟩,
  ⟨3966893,4221609⟩,
  ⟨3966747,4221472⟩,
  ⟨3966601,4221334⟩,
  ⟨3966455,4221196⟩,
  ⟨3966310,4221058⟩,
  ⟨3966164,4220921⟩,
  ⟨3966018,4220783⟩,
  ⟨3965873,4220645⟩,
  ⟨3965727,4220508⟩,
  ⟨3965582,4220370⟩,
  ⟨3965437,4220233⟩,
  ⟨3965291,4220095⟩,
  ⟨3965146,4219958⟩,
  ⟨3965001,4219821⟩,
  ⟨3964855,4219683⟩,
  ⟨3964710,4219546⟩,
  ⟨3964565,4219409⟩,
  ⟨3964420,4219272⟩,
  ⟨3964275,4219134⟩,
  ⟨3964130,4218997⟩,
  ⟨3963985,4218860⟩,
  ⟨3963840,4218723⟩,
  ⟨3963695,4218586⟩,
  ⟨3963550,4218449⟩,
  ⟨3963405,4218312⟩,
  ⟨3963260,4218175⟩
]

theorem screenA156000Block03264_03296 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03264 screenA156000Boundary03296 screenA156000Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 3264 screenA156000Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows03296_03328 : List CellEndpoint := [
  ⟨3963115,4218038⟩,
  ⟨3962971,4217902⟩,
  ⟨3962826,4217765⟩,
  ⟨3962681,4217628⟩,
  ⟨3962537,4217491⟩,
  ⟨3962392,4217355⟩,
  ⟨3962247,4217218⟩,
  ⟨3962103,4217081⟩,
  ⟨3961958,4216945⟩,
  ⟨3961814,4216808⟩,
  ⟨3961670,4216672⟩,
  ⟨3961525,4216535⟩,
  ⟨3961381,4216399⟩,
  ⟨3961237,4216262⟩,
  ⟨3961092,4216126⟩,
  ⟨3960948,4215990⟩,
  ⟨3960804,4215854⟩,
  ⟨3960660,4215717⟩,
  ⟨3960516,4215581⟩,
  ⟨3960372,4215445⟩,
  ⟨3960228,4215309⟩,
  ⟨3960084,4215173⟩,
  ⟨3959940,4215037⟩,
  ⟨3959796,4214901⟩,
  ⟨3959652,4214765⟩,
  ⟨3959508,4214629⟩,
  ⟨3959364,4214493⟩,
  ⟨3959221,4214357⟩,
  ⟨3959077,4214221⟩,
  ⟨3958933,4214085⟩,
  ⟨3958790,4213950⟩,
  ⟨3958646,4213814⟩
]

theorem screenA156000Block03296_03328 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03296 screenA156000Boundary03328 screenA156000Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 3296 screenA156000Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows03328_03360 : List CellEndpoint := [
  ⟨3958503,4213678⟩,
  ⟨3958359,4213543⟩,
  ⟨3958216,4213407⟩,
  ⟨3958072,4213271⟩,
  ⟨3957929,4213136⟩,
  ⟨3957785,4213000⟩,
  ⟨3957642,4212865⟩,
  ⟨3957499,4212729⟩,
  ⟨3957356,4212594⟩,
  ⟨3957212,4212459⟩,
  ⟨3957069,4212323⟩,
  ⟨3956926,4212188⟩,
  ⟨3956783,4212053⟩,
  ⟨3956640,4211918⟩,
  ⟨3956497,4211782⟩,
  ⟨3956354,4211647⟩,
  ⟨3956211,4211512⟩,
  ⟨3956068,4211377⟩,
  ⟨3955925,4211242⟩,
  ⟨3955783,4211107⟩,
  ⟨3955640,4210972⟩,
  ⟨3955497,4210837⟩,
  ⟨3955354,4210702⟩,
  ⟨3955212,4210568⟩,
  ⟨3955069,4210433⟩,
  ⟨3954926,4210298⟩,
  ⟨3954784,4210163⟩,
  ⟨3954641,4210029⟩,
  ⟨3954499,4209894⟩,
  ⟨3954356,4209759⟩,
  ⟨3954214,4209625⟩,
  ⟨3954072,4209490⟩
]

theorem screenA156000Block03328_03360 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03328 screenA156000Boundary03360 screenA156000Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 3328 screenA156000Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows03360_03392 : List CellEndpoint := [
  ⟨3953929,4209356⟩,
  ⟨3953787,4209221⟩,
  ⟨3953645,4209087⟩,
  ⟨3953503,4208952⟩,
  ⟨3953360,4208818⟩,
  ⟨3953218,4208684⟩,
  ⟨3953076,4208549⟩,
  ⟨3952934,4208415⟩,
  ⟨3952792,4208281⟩,
  ⟨3952650,4208147⟩,
  ⟨3952508,4208012⟩,
  ⟨3952366,4207878⟩,
  ⟨3952224,4207744⟩,
  ⟨3952083,4207610⟩,
  ⟨3951941,4207476⟩,
  ⟨3951799,4207342⟩,
  ⟨3951657,4207208⟩,
  ⟨3951516,4207074⟩,
  ⟨3951374,4206940⟩,
  ⟨3951232,4206807⟩,
  ⟨3951091,4206673⟩,
  ⟨3950949,4206539⟩,
  ⟨3950808,4206405⟩,
  ⟨3950666,4206272⟩,
  ⟨3950525,4206138⟩,
  ⟨3950383,4206004⟩,
  ⟨3950242,4205871⟩,
  ⟨3950101,4205737⟩,
  ⟨3949959,4205604⟩,
  ⟨3949818,4205470⟩,
  ⟨3949677,4205337⟩,
  ⟨3949536,4205203⟩
]

theorem screenA156000Block03360_03392 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03360 screenA156000Boundary03392 screenA156000Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 3360 screenA156000Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows03392_03424 : List CellEndpoint := [
  ⟨3949395,4205070⟩,
  ⟨3949254,4204937⟩,
  ⟨3949112,4204803⟩,
  ⟨3948971,4204670⟩,
  ⟨3948830,4204537⟩,
  ⟨3948690,4204404⟩,
  ⟨3948549,4204270⟩,
  ⟨3948408,4204137⟩,
  ⟨3948267,4204004⟩,
  ⟨3948126,4203871⟩,
  ⟨3947985,4203738⟩,
  ⟨3947845,4203605⟩,
  ⟨3947704,4203472⟩,
  ⟨3947563,4203339⟩,
  ⟨3947423,4203206⟩,
  ⟨3947282,4203074⟩,
  ⟨3947142,4202941⟩,
  ⟨3947001,4202808⟩,
  ⟨3946861,4202675⟩,
  ⟨3946720,4202543⟩,
  ⟨3946580,4202410⟩,
  ⟨3946439,4202277⟩,
  ⟨3946299,4202145⟩,
  ⟨3946159,4202012⟩,
  ⟨3946019,4201880⟩,
  ⟨3945878,4201747⟩,
  ⟨3945738,4201615⟩,
  ⟨3945598,4201482⟩,
  ⟨3945458,4201350⟩,
  ⟨3945318,4201217⟩,
  ⟨3945178,4201085⟩,
  ⟨3945038,4200953⟩
]

theorem screenA156000Block03392_03424 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03392 screenA156000Boundary03424 screenA156000Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 3392 screenA156000Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows03424_03456 : List CellEndpoint := [
  ⟨3944898,4200821⟩,
  ⟨3944758,4200688⟩,
  ⟨3944618,4200556⟩,
  ⟨3944478,4200424⟩,
  ⟨3944338,4200292⟩,
  ⟨3944199,4200160⟩,
  ⟨3944059,4200028⟩,
  ⟨3943919,4199896⟩,
  ⟨3943780,4199764⟩,
  ⟨3943640,4199632⟩,
  ⟨3943500,4199500⟩,
  ⟨3943361,4199368⟩,
  ⟨3943221,4199236⟩,
  ⟨3943082,4199105⟩,
  ⟨3942942,4198973⟩,
  ⟨3942803,4198841⟩,
  ⟨3942664,4198709⟩,
  ⟨3942524,4198578⟩,
  ⟨3942385,4198446⟩,
  ⟨3942246,4198315⟩,
  ⟨3942106,4198183⟩,
  ⟨3941967,4198051⟩,
  ⟨3941828,4197920⟩,
  ⟨3941689,4197789⟩,
  ⟨3941550,4197657⟩,
  ⟨3941411,4197526⟩,
  ⟨3941272,4197394⟩,
  ⟨3941133,4197263⟩,
  ⟨3940994,4197132⟩,
  ⟨3940855,4197001⟩,
  ⟨3940716,4196869⟩,
  ⟨3940577,4196738⟩
]

theorem screenA156000Block03424_03456 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03424 screenA156000Boundary03456 screenA156000Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 3424 screenA156000Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows03456_03488 : List CellEndpoint := [
  ⟨3940438,4196607⟩,
  ⟨3940300,4196476⟩,
  ⟨3940161,4196345⟩,
  ⟨3940022,4196214⟩,
  ⟨3939884,4196083⟩,
  ⟨3939745,4195952⟩,
  ⟨3939606,4195821⟩,
  ⟨3939468,4195690⟩,
  ⟨3939329,4195559⟩,
  ⟨3939191,4195428⟩,
  ⟨3939052,4195297⟩,
  ⟨3938914,4195167⟩,
  ⟨3938776,4195036⟩,
  ⟨3938637,4194905⟩,
  ⟨3938499,4194775⟩,
  ⟨3938361,4194644⟩,
  ⟨3938222,4194513⟩,
  ⟨3938084,4194383⟩,
  ⟨3937946,4194252⟩,
  ⟨3937808,4194122⟩,
  ⟨3937670,4193991⟩,
  ⟨3937532,4193861⟩,
  ⟨3937394,4193731⟩,
  ⟨3937256,4193600⟩,
  ⟨3937118,4193470⟩,
  ⟨3936980,4193340⟩,
  ⟨3936842,4193209⟩,
  ⟨3936704,4193079⟩,
  ⟨3936566,4192949⟩,
  ⟨3936429,4192819⟩,
  ⟨3936291,4192689⟩,
  ⟨3936153,4192558⟩
]

theorem screenA156000Block03456_03488 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03456 screenA156000Boundary03488 screenA156000Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 3456 screenA156000Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows03488_03520 : List CellEndpoint := [
  ⟨3936015,4192428⟩,
  ⟨3935878,4192298⟩,
  ⟨3935740,4192168⟩,
  ⟨3935603,4192038⟩,
  ⟨3935465,4191909⟩,
  ⟨3935328,4191779⟩,
  ⟨3935190,4191649⟩,
  ⟨3935053,4191519⟩,
  ⟨3934915,4191389⟩,
  ⟨3934778,4191259⟩,
  ⟨3934641,4191130⟩,
  ⟨3934503,4191000⟩,
  ⟨3934366,4190870⟩,
  ⟨3934229,4190741⟩,
  ⟨3934092,4190611⟩,
  ⟨3933955,4190482⟩,
  ⟨3933817,4190352⟩,
  ⟨3933680,4190223⟩,
  ⟨3933543,4190093⟩,
  ⟨3933406,4189964⟩,
  ⟨3933269,4189834⟩,
  ⟨3933132,4189705⟩,
  ⟨3932996,4189576⟩,
  ⟨3932859,4189446⟩,
  ⟨3932722,4189317⟩,
  ⟨3932585,4189188⟩,
  ⟨3932448,4189059⟩,
  ⟨3932312,4188930⟩,
  ⟨3932175,4188800⟩,
  ⟨3932038,4188671⟩,
  ⟨3931902,4188542⟩,
  ⟨3931765,4188413⟩
]

theorem screenA156000Block03488_03520 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03488 screenA156000Boundary03520 screenA156000Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 3488 screenA156000Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows03520_03552 : List CellEndpoint := [
  ⟨3931628,4188284⟩,
  ⟨3931492,4188155⟩,
  ⟨3931355,4188026⟩,
  ⟨3931219,4187897⟩,
  ⟨3931083,4187769⟩,
  ⟨3930946,4187640⟩,
  ⟨3930810,4187511⟩,
  ⟨3930673,4187382⟩,
  ⟨3930537,4187254⟩,
  ⟨3930401,4187125⟩,
  ⟨3930265,4186996⟩,
  ⟨3930129,4186868⟩,
  ⟨3929992,4186739⟩,
  ⟨3929856,4186610⟩,
  ⟨3929720,4186482⟩,
  ⟨3929584,4186353⟩,
  ⟨3929448,4186225⟩,
  ⟨3929312,4186096⟩,
  ⟨3929176,4185968⟩,
  ⟨3929040,4185840⟩,
  ⟨3928905,4185711⟩,
  ⟨3928769,4185583⟩,
  ⟨3928633,4185455⟩,
  ⟨3928497,4185327⟩,
  ⟨3928361,4185198⟩,
  ⟨3928226,4185070⟩,
  ⟨3928090,4184942⟩,
  ⟨3927954,4184814⟩,
  ⟨3927819,4184686⟩,
  ⟨3927683,4184558⟩,
  ⟨3927548,4184430⟩,
  ⟨3927412,4184302⟩
]

theorem screenA156000Block03520_03552 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03520 screenA156000Boundary03552 screenA156000Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 3520 screenA156000Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows03552_03584 : List CellEndpoint := [
  ⟨3927277,4184174⟩,
  ⟨3927141,4184046⟩,
  ⟨3927006,4183918⟩,
  ⟨3926871,4183790⟩,
  ⟨3926735,4183662⟩,
  ⟨3926600,4183535⟩,
  ⟨3926465,4183407⟩,
  ⟨3926329,4183279⟩,
  ⟨3926194,4183152⟩,
  ⟨3926059,4183024⟩,
  ⟨3925924,4182896⟩,
  ⟨3925789,4182769⟩,
  ⟨3925654,4182641⟩,
  ⟨3925519,4182514⟩,
  ⟨3925384,4182386⟩,
  ⟨3925249,4182259⟩,
  ⟨3925114,4182131⟩,
  ⟨3924979,4182004⟩,
  ⟨3924844,4181876⟩,
  ⟨3924709,4181749⟩,
  ⟨3924575,4181622⟩,
  ⟨3924440,4181495⟩,
  ⟨3924305,4181367⟩,
  ⟨3924170,4181240⟩,
  ⟨3924036,4181113⟩,
  ⟨3923901,4180986⟩,
  ⟨3923767,4180859⟩,
  ⟨3923632,4180732⟩,
  ⟨3923498,4180605⟩,
  ⟨3923363,4180478⟩,
  ⟨3923229,4180351⟩,
  ⟨3923094,4180224⟩
]

theorem screenA156000Block03552_03584 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03552 screenA156000Boundary03584 screenA156000Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 3552 screenA156000Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows03072_03136 : List CellEndpoint := screenA156000Rows03072_03104++screenA156000Rows03104_03136
theorem screenA156000Block03072_03136 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03072 screenA156000Boundary03136 screenA156000Rows03072_03136 :=
  screenA156000Block03072_03104.append screenA156000Block03104_03136

def screenA156000Rows03136_03200 : List CellEndpoint := screenA156000Rows03136_03168++screenA156000Rows03168_03200
theorem screenA156000Block03136_03200 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03136 screenA156000Boundary03200 screenA156000Rows03136_03200 :=
  screenA156000Block03136_03168.append screenA156000Block03168_03200

def screenA156000Rows03072_03200 : List CellEndpoint := screenA156000Rows03072_03136++screenA156000Rows03136_03200
theorem screenA156000Block03072_03200 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03072 screenA156000Boundary03200 screenA156000Rows03072_03200 :=
  screenA156000Block03072_03136.append screenA156000Block03136_03200

def screenA156000Rows03200_03264 : List CellEndpoint := screenA156000Rows03200_03232++screenA156000Rows03232_03264
theorem screenA156000Block03200_03264 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03200 screenA156000Boundary03264 screenA156000Rows03200_03264 :=
  screenA156000Block03200_03232.append screenA156000Block03232_03264

def screenA156000Rows03264_03328 : List CellEndpoint := screenA156000Rows03264_03296++screenA156000Rows03296_03328
theorem screenA156000Block03264_03328 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03264 screenA156000Boundary03328 screenA156000Rows03264_03328 :=
  screenA156000Block03264_03296.append screenA156000Block03296_03328

def screenA156000Rows03200_03328 : List CellEndpoint := screenA156000Rows03200_03264++screenA156000Rows03264_03328
theorem screenA156000Block03200_03328 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03200 screenA156000Boundary03328 screenA156000Rows03200_03328 :=
  screenA156000Block03200_03264.append screenA156000Block03264_03328

def screenA156000Rows03072_03328 : List CellEndpoint := screenA156000Rows03072_03200++screenA156000Rows03200_03328
theorem screenA156000Block03072_03328 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03072 screenA156000Boundary03328 screenA156000Rows03072_03328 :=
  screenA156000Block03072_03200.append screenA156000Block03200_03328

def screenA156000Rows03328_03392 : List CellEndpoint := screenA156000Rows03328_03360++screenA156000Rows03360_03392
theorem screenA156000Block03328_03392 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03328 screenA156000Boundary03392 screenA156000Rows03328_03392 :=
  screenA156000Block03328_03360.append screenA156000Block03360_03392

def screenA156000Rows03392_03456 : List CellEndpoint := screenA156000Rows03392_03424++screenA156000Rows03424_03456
theorem screenA156000Block03392_03456 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03392 screenA156000Boundary03456 screenA156000Rows03392_03456 :=
  screenA156000Block03392_03424.append screenA156000Block03424_03456

def screenA156000Rows03328_03456 : List CellEndpoint := screenA156000Rows03328_03392++screenA156000Rows03392_03456
theorem screenA156000Block03328_03456 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03328 screenA156000Boundary03456 screenA156000Rows03328_03456 :=
  screenA156000Block03328_03392.append screenA156000Block03392_03456

def screenA156000Rows03456_03520 : List CellEndpoint := screenA156000Rows03456_03488++screenA156000Rows03488_03520
theorem screenA156000Block03456_03520 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03456 screenA156000Boundary03520 screenA156000Rows03456_03520 :=
  screenA156000Block03456_03488.append screenA156000Block03488_03520

def screenA156000Rows03520_03584 : List CellEndpoint := screenA156000Rows03520_03552++screenA156000Rows03552_03584
theorem screenA156000Block03520_03584 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03520 screenA156000Boundary03584 screenA156000Rows03520_03584 :=
  screenA156000Block03520_03552.append screenA156000Block03552_03584

def screenA156000Rows03456_03584 : List CellEndpoint := screenA156000Rows03456_03520++screenA156000Rows03520_03584
theorem screenA156000Block03456_03584 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03456 screenA156000Boundary03584 screenA156000Rows03456_03584 :=
  screenA156000Block03456_03520.append screenA156000Block03520_03584

def screenA156000Rows03328_03584 : List CellEndpoint := screenA156000Rows03328_03456++screenA156000Rows03456_03584
theorem screenA156000Block03328_03584 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03328 screenA156000Boundary03584 screenA156000Rows03328_03584 :=
  screenA156000Block03328_03456.append screenA156000Block03456_03584

def screenA156000Rows03072_03584 : List CellEndpoint := screenA156000Rows03072_03328++screenA156000Rows03328_03584
theorem screenA156000Block03072_03584 : GridCertificateBlock screenA156000Parameters screenA156000Boundary03072 screenA156000Boundary03584 screenA156000Rows03072_03584 :=
  screenA156000Block03072_03328.append screenA156000Block03328_03584

end V8.RealModel.ScreenGrid
