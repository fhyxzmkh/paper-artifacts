import V8Math.ScreenA101300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA101300Rows04096_04128 : List CellEndpoint := [
  ⟨3743792,4011297⟩,
  ⟨3743669,4011182⟩,
  ⟨3743547,4011067⟩,
  ⟨3743424,4010951⟩,
  ⟨3743302,4010836⟩,
  ⟨3743179,4010721⟩,
  ⟨3743057,4010606⟩,
  ⟨3742934,4010491⟩,
  ⟨3742812,4010376⟩,
  ⟨3742689,4010261⟩,
  ⟨3742567,4010146⟩,
  ⟨3742445,4010031⟩,
  ⟨3742322,4009916⟩,
  ⟨3742200,4009801⟩,
  ⟨3742078,4009686⟩,
  ⟨3741955,4009571⟩,
  ⟨3741833,4009456⟩,
  ⟨3741711,4009341⟩,
  ⟨3741589,4009226⟩,
  ⟨3741467,4009112⟩,
  ⟨3741345,4008997⟩,
  ⟨3741222,4008882⟩,
  ⟨3741100,4008767⟩,
  ⟨3740978,4008653⟩,
  ⟨3740856,4008538⟩,
  ⟨3740734,4008423⟩,
  ⟨3740612,4008309⟩,
  ⟨3740490,4008194⟩,
  ⟨3740368,4008080⟩,
  ⟨3740247,4007965⟩,
  ⟨3740125,4007850⟩,
  ⟨3740003,4007736⟩
]

theorem screenA101300Block04096_04128 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04096 screenA101300Boundary04128 screenA101300Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 4096 screenA101300Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows04128_04160 : List CellEndpoint := [
  ⟨3739881,4007622⟩,
  ⟨3739759,4007507⟩,
  ⟨3739638,4007393⟩,
  ⟨3739516,4007278⟩,
  ⟨3739394,4007164⟩,
  ⟨3739272,4007050⟩,
  ⟨3739151,4006935⟩,
  ⟨3739029,4006821⟩,
  ⟨3738908,4006707⟩,
  ⟨3738786,4006592⟩,
  ⟨3738664,4006478⟩,
  ⟨3738543,4006364⟩,
  ⟨3738421,4006250⟩,
  ⟨3738300,4006136⟩,
  ⟨3738179,4006021⟩,
  ⟨3738057,4005907⟩,
  ⟨3737936,4005793⟩,
  ⟨3737814,4005679⟩,
  ⟨3737693,4005565⟩,
  ⟨3737572,4005451⟩,
  ⟨3737450,4005337⟩,
  ⟨3737329,4005223⟩,
  ⟨3737208,4005109⟩,
  ⟨3737087,4004995⟩,
  ⟨3736966,4004882⟩,
  ⟨3736844,4004768⟩,
  ⟨3736723,4004654⟩,
  ⟨3736602,4004540⟩,
  ⟨3736481,4004426⟩,
  ⟨3736360,4004313⟩,
  ⟨3736239,4004199⟩,
  ⟨3736118,4004085⟩
]

theorem screenA101300Block04128_04160 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04128 screenA101300Boundary04160 screenA101300Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 4128 screenA101300Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows04160_04192 : List CellEndpoint := [
  ⟨3735997,4003971⟩,
  ⟨3735876,4003858⟩,
  ⟨3735755,4003744⟩,
  ⟨3735634,4003630⟩,
  ⟨3735513,4003517⟩,
  ⟨3735392,4003403⟩,
  ⟨3735272,4003290⟩,
  ⟨3735151,4003176⟩,
  ⟨3735030,4003063⟩,
  ⟨3734909,4002949⟩,
  ⟨3734788,4002836⟩,
  ⟨3734668,4002722⟩,
  ⟨3734547,4002609⟩,
  ⟨3734426,4002496⟩,
  ⟨3734306,4002382⟩,
  ⟨3734185,4002269⟩,
  ⟨3734065,4002156⟩,
  ⟨3733944,4002042⟩,
  ⟨3733824,4001929⟩,
  ⟨3733703,4001816⟩,
  ⟨3733583,4001703⟩,
  ⟨3733462,4001590⟩,
  ⟨3733342,4001476⟩,
  ⟨3733221,4001363⟩,
  ⟨3733101,4001250⟩,
  ⟨3732981,4001137⟩,
  ⟨3732860,4001024⟩,
  ⟨3732740,4000911⟩,
  ⟨3732620,4000798⟩,
  ⟨3732499,4000685⟩,
  ⟨3732379,4000572⟩,
  ⟨3732259,4000459⟩
]

theorem screenA101300Block04160_04192 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04160 screenA101300Boundary04192 screenA101300Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 4160 screenA101300Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows04192_04224 : List CellEndpoint := [
  ⟨3732139,4000346⟩,
  ⟨3732019,4000233⟩,
  ⟨3731899,4000121⟩,
  ⟨3731778,4000008⟩,
  ⟨3731658,3999895⟩,
  ⟨3731538,3999782⟩,
  ⟨3731418,3999669⟩,
  ⟨3731298,3999557⟩,
  ⟨3731178,3999444⟩,
  ⟨3731058,3999331⟩,
  ⟨3730938,3999219⟩,
  ⟨3730819,3999106⟩,
  ⟨3730699,3998993⟩,
  ⟨3730579,3998881⟩,
  ⟨3730459,3998768⟩,
  ⟨3730339,3998656⟩,
  ⟨3730219,3998543⟩,
  ⟨3730100,3998430⟩,
  ⟨3729980,3998318⟩,
  ⟨3729860,3998206⟩,
  ⟨3729741,3998093⟩,
  ⟨3729621,3997981⟩,
  ⟨3729501,3997868⟩,
  ⟨3729382,3997756⟩,
  ⟨3729262,3997644⟩,
  ⟨3729143,3997531⟩,
  ⟨3729023,3997419⟩,
  ⟨3728904,3997307⟩,
  ⟨3728784,3997195⟩,
  ⟨3728665,3997082⟩,
  ⟨3728545,3996970⟩,
  ⟨3728426,3996858⟩
]

theorem screenA101300Block04192_04224 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04192 screenA101300Boundary04224 screenA101300Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 4192 screenA101300Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows04224_04256 : List CellEndpoint := [
  ⟨3728306,3996746⟩,
  ⟨3728187,3996634⟩,
  ⟨3728068,3996522⟩,
  ⟨3727948,3996410⟩,
  ⟨3727829,3996297⟩,
  ⟨3727710,3996185⟩,
  ⟨3727591,3996073⟩,
  ⟨3727471,3995961⟩,
  ⟨3727352,3995850⟩,
  ⟨3727233,3995738⟩,
  ⟨3727114,3995626⟩,
  ⟨3726995,3995514⟩,
  ⟨3726876,3995402⟩,
  ⟨3726757,3995290⟩,
  ⟨3726638,3995178⟩,
  ⟨3726519,3995066⟩,
  ⟨3726400,3994955⟩,
  ⟨3726281,3994843⟩,
  ⟨3726162,3994731⟩,
  ⟨3726043,3994620⟩,
  ⟨3725924,3994508⟩,
  ⟨3725805,3994396⟩,
  ⟨3725686,3994285⟩,
  ⟨3725568,3994173⟩,
  ⟨3725449,3994061⟩,
  ⟨3725330,3993950⟩,
  ⟨3725211,3993838⟩,
  ⟨3725093,3993727⟩,
  ⟨3724974,3993615⟩,
  ⟨3724855,3993504⟩,
  ⟨3724737,3993392⟩,
  ⟨3724618,3993281⟩
]

theorem screenA101300Block04224_04256 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04224 screenA101300Boundary04256 screenA101300Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 4224 screenA101300Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows04256_04288 : List CellEndpoint := [
  ⟨3724499,3993170⟩,
  ⟨3724381,3993058⟩,
  ⟨3724262,3992947⟩,
  ⟨3724144,3992836⟩,
  ⟨3724025,3992724⟩,
  ⟨3723907,3992613⟩,
  ⟨3723788,3992502⟩,
  ⟨3723670,3992391⟩,
  ⟨3723552,3992279⟩,
  ⟨3723433,3992168⟩,
  ⟨3723315,3992057⟩,
  ⟨3723197,3991946⟩,
  ⟨3723078,3991835⟩,
  ⟨3722960,3991724⟩,
  ⟨3722842,3991613⟩,
  ⟨3722724,3991502⟩,
  ⟨3722605,3991391⟩,
  ⟨3722487,3991280⟩,
  ⟨3722369,3991169⟩,
  ⟨3722251,3991058⟩,
  ⟨3722133,3990947⟩,
  ⟨3722015,3990836⟩,
  ⟨3721897,3990725⟩,
  ⟨3721779,3990614⟩,
  ⟨3721661,3990503⟩,
  ⟨3721543,3990392⟩,
  ⟨3721425,3990282⟩,
  ⟨3721307,3990171⟩,
  ⟨3721189,3990060⟩,
  ⟨3721071,3989949⟩,
  ⟨3720953,3989839⟩,
  ⟨3720835,3989728⟩
]

theorem screenA101300Block04256_04288 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04256 screenA101300Boundary04288 screenA101300Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 4256 screenA101300Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows04288_04320 : List CellEndpoint := [
  ⟨3720717,3989617⟩,
  ⟨3720600,3989507⟩,
  ⟨3720482,3989396⟩,
  ⟨3720364,3989286⟩,
  ⟨3720246,3989175⟩,
  ⟨3720129,3989064⟩,
  ⟨3720011,3988954⟩,
  ⟨3719893,3988843⟩,
  ⟨3719776,3988733⟩,
  ⟨3719658,3988623⟩,
  ⟨3719541,3988512⟩,
  ⟨3719423,3988402⟩,
  ⟨3719306,3988291⟩,
  ⟨3719188,3988181⟩,
  ⟨3719071,3988071⟩,
  ⟨3718953,3987960⟩,
  ⟨3718836,3987850⟩,
  ⟨3718718,3987740⟩,
  ⟨3718601,3987630⟩,
  ⟨3718484,3987519⟩,
  ⟨3718366,3987409⟩,
  ⟨3718249,3987299⟩,
  ⟨3718132,3987189⟩,
  ⟨3718014,3987079⟩,
  ⟨3717897,3986969⟩,
  ⟨3717780,3986859⟩,
  ⟨3717663,3986749⟩,
  ⟨3717546,3986638⟩,
  ⟨3717428,3986528⟩,
  ⟨3717311,3986418⟩,
  ⟨3717194,3986309⟩,
  ⟨3717077,3986199⟩
]

theorem screenA101300Block04288_04320 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04288 screenA101300Boundary04320 screenA101300Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 4288 screenA101300Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows04320_04352 : List CellEndpoint := [
  ⟨3716960,3986089⟩,
  ⟨3716843,3985979⟩,
  ⟨3716726,3985869⟩,
  ⟨3716609,3985759⟩,
  ⟨3716492,3985649⟩,
  ⟨3716375,3985539⟩,
  ⟨3716258,3985430⟩,
  ⟨3716141,3985320⟩,
  ⟨3716025,3985210⟩,
  ⟨3715908,3985100⟩,
  ⟨3715791,3984991⟩,
  ⟨3715674,3984881⟩,
  ⟨3715557,3984771⟩,
  ⟨3715441,3984662⟩,
  ⟨3715324,3984552⟩,
  ⟨3715207,3984443⟩,
  ⟨3715091,3984333⟩,
  ⟨3714974,3984224⟩,
  ⟨3714857,3984114⟩,
  ⟨3714741,3984005⟩,
  ⟨3714624,3983895⟩,
  ⟨3714508,3983786⟩,
  ⟨3714391,3983676⟩,
  ⟨3714275,3983567⟩,
  ⟨3714158,3983457⟩,
  ⟨3714042,3983348⟩,
  ⟨3713925,3983239⟩,
  ⟨3713809,3983129⟩,
  ⟨3713692,3983020⟩,
  ⟨3713576,3982911⟩,
  ⟨3713460,3982802⟩,
  ⟨3713343,3982692⟩
]

theorem screenA101300Block04320_04352 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04320 screenA101300Boundary04352 screenA101300Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 4320 screenA101300Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows04352_04384 : List CellEndpoint := [
  ⟨3713227,3982583⟩,
  ⟨3713111,3982474⟩,
  ⟨3712995,3982365⟩,
  ⟨3712878,3982256⟩,
  ⟨3712762,3982147⟩,
  ⟨3712646,3982038⟩,
  ⟨3712530,3981929⟩,
  ⟨3712414,3981819⟩,
  ⟨3712298,3981710⟩,
  ⟨3712182,3981601⟩,
  ⟨3712065,3981493⟩,
  ⟨3711949,3981384⟩,
  ⟨3711833,3981275⟩,
  ⟨3711717,3981166⟩,
  ⟨3711601,3981057⟩,
  ⟨3711486,3980948⟩,
  ⟨3711370,3980839⟩,
  ⟨3711254,3980730⟩,
  ⟨3711138,3980622⟩,
  ⟨3711022,3980513⟩,
  ⟨3710906,3980404⟩,
  ⟨3710790,3980295⟩,
  ⟨3710675,3980187⟩,
  ⟨3710559,3980078⟩,
  ⟨3710443,3979969⟩,
  ⟨3710327,3979861⟩,
  ⟨3710212,3979752⟩,
  ⟨3710096,3979643⟩,
  ⟨3709980,3979535⟩,
  ⟨3709865,3979426⟩,
  ⟨3709749,3979318⟩,
  ⟨3709634,3979209⟩
]

theorem screenA101300Block04352_04384 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04352 screenA101300Boundary04384 screenA101300Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 4352 screenA101300Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows04384_04416 : List CellEndpoint := [
  ⟨3709518,3979101⟩,
  ⟨3709402,3978992⟩,
  ⟨3709287,3978884⟩,
  ⟨3709171,3978775⟩,
  ⟨3709056,3978667⟩,
  ⟨3708941,3978559⟩,
  ⟨3708825,3978450⟩,
  ⟨3708710,3978342⟩,
  ⟨3708594,3978234⟩,
  ⟨3708479,3978125⟩,
  ⟨3708364,3978017⟩,
  ⟨3708248,3977909⟩,
  ⟨3708133,3977801⟩,
  ⟨3708018,3977692⟩,
  ⟨3707903,3977584⟩,
  ⟨3707787,3977476⟩,
  ⟨3707672,3977368⟩,
  ⟨3707557,3977260⟩,
  ⟨3707442,3977152⟩,
  ⟨3707327,3977044⟩,
  ⟨3707212,3976936⟩,
  ⟨3707097,3976828⟩,
  ⟨3706982,3976720⟩,
  ⟨3706867,3976612⟩,
  ⟨3706752,3976504⟩,
  ⟨3706637,3976396⟩,
  ⟨3706522,3976288⟩,
  ⟨3706407,3976180⟩,
  ⟨3706292,3976072⟩,
  ⟨3706177,3975964⟩,
  ⟨3706062,3975856⟩,
  ⟨3705947,3975749⟩
]

theorem screenA101300Block04384_04416 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04384 screenA101300Boundary04416 screenA101300Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 4384 screenA101300Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows04416_04448 : List CellEndpoint := [
  ⟨3705832,3975641⟩,
  ⟨3705718,3975533⟩,
  ⟨3705603,3975425⟩,
  ⟨3705488,3975318⟩,
  ⟨3705373,3975210⟩,
  ⟨3705259,3975102⟩,
  ⟨3705144,3974995⟩,
  ⟨3705029,3974887⟩,
  ⟨3704915,3974779⟩,
  ⟨3704800,3974672⟩,
  ⟨3704686,3974564⟩,
  ⟨3704571,3974457⟩,
  ⟨3704456,3974349⟩,
  ⟨3704342,3974242⟩,
  ⟨3704227,3974134⟩,
  ⟨3704113,3974027⟩,
  ⟨3703999,3973919⟩,
  ⟨3703884,3973812⟩,
  ⟨3703770,3973704⟩,
  ⟨3703655,3973597⟩,
  ⟨3703541,3973490⟩,
  ⟨3703427,3973382⟩,
  ⟨3703312,3973275⟩,
  ⟨3703198,3973168⟩,
  ⟨3703084,3973061⟩,
  ⟨3702969,3972953⟩,
  ⟨3702855,3972846⟩,
  ⟨3702741,3972739⟩,
  ⟨3702627,3972632⟩,
  ⟨3702513,3972525⟩,
  ⟨3702399,3972417⟩,
  ⟨3702284,3972310⟩
]

theorem screenA101300Block04416_04448 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04416 screenA101300Boundary04448 screenA101300Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 4416 screenA101300Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows04448_04480 : List CellEndpoint := [
  ⟨3702170,3972203⟩,
  ⟨3702056,3972096⟩,
  ⟨3701942,3971989⟩,
  ⟨3701828,3971882⟩,
  ⟨3701714,3971775⟩,
  ⟨3701600,3971668⟩,
  ⟨3701486,3971561⟩,
  ⟨3701372,3971454⟩,
  ⟨3701258,3971347⟩,
  ⟨3701144,3971240⟩,
  ⟨3701031,3971134⟩,
  ⟨3700917,3971027⟩,
  ⟨3700803,3970920⟩,
  ⟨3700689,3970813⟩,
  ⟨3700575,3970706⟩,
  ⟨3700462,3970599⟩,
  ⟨3700348,3970493⟩,
  ⟨3700234,3970386⟩,
  ⟨3700120,3970279⟩,
  ⟨3700007,3970173⟩,
  ⟨3699893,3970066⟩,
  ⟨3699780,3969959⟩,
  ⟨3699666,3969853⟩,
  ⟨3699552,3969746⟩,
  ⟨3699439,3969639⟩,
  ⟨3699325,3969533⟩,
  ⟨3699212,3969426⟩,
  ⟨3699098,3969320⟩,
  ⟨3698985,3969213⟩,
  ⟨3698871,3969107⟩,
  ⟨3698758,3969000⟩,
  ⟨3698644,3968894⟩
]

theorem screenA101300Block04448_04480 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04448 screenA101300Boundary04480 screenA101300Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 4448 screenA101300Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows04480_04512 : List CellEndpoint := [
  ⟨3698531,3968788⟩,
  ⟨3698418,3968681⟩,
  ⟨3698304,3968575⟩,
  ⟨3698191,3968469⟩,
  ⟨3698078,3968362⟩,
  ⟨3697964,3968256⟩,
  ⟨3697851,3968150⟩,
  ⟨3697738,3968043⟩,
  ⟨3697625,3967937⟩,
  ⟨3697512,3967831⟩,
  ⟨3697398,3967725⟩,
  ⟨3697285,3967619⟩,
  ⟨3697172,3967512⟩,
  ⟨3697059,3967406⟩,
  ⟨3696946,3967300⟩,
  ⟨3696833,3967194⟩,
  ⟨3696720,3967088⟩,
  ⟨3696607,3966982⟩,
  ⟨3696494,3966876⟩,
  ⟨3696381,3966770⟩,
  ⟨3696268,3966664⟩,
  ⟨3696155,3966558⟩,
  ⟨3696042,3966452⟩,
  ⟨3695929,3966346⟩,
  ⟨3695817,3966240⟩,
  ⟨3695704,3966134⟩,
  ⟨3695591,3966028⟩,
  ⟨3695478,3965923⟩,
  ⟨3695365,3965817⟩,
  ⟨3695253,3965711⟩,
  ⟨3695140,3965605⟩,
  ⟨3695027,3965499⟩
]

theorem screenA101300Block04480_04512 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04480 screenA101300Boundary04512 screenA101300Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 4480 screenA101300Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows04512_04544 : List CellEndpoint := [
  ⟨3694914,3965394⟩,
  ⟨3694802,3965288⟩,
  ⟨3694689,3965182⟩,
  ⟨3694577,3965077⟩,
  ⟨3694464,3964971⟩,
  ⟨3694351,3964865⟩,
  ⟨3694239,3964760⟩,
  ⟨3694126,3964654⟩,
  ⟨3694014,3964549⟩,
  ⟨3693901,3964443⟩,
  ⟨3693789,3964338⟩,
  ⟨3693676,3964232⟩,
  ⟨3693564,3964127⟩,
  ⟨3693452,3964021⟩,
  ⟨3693339,3963916⟩,
  ⟨3693227,3963810⟩,
  ⟨3693115,3963705⟩,
  ⟨3693002,3963599⟩,
  ⟨3692890,3963494⟩,
  ⟨3692778,3963389⟩,
  ⟨3692665,3963283⟩,
  ⟨3692553,3963178⟩,
  ⟨3692441,3963073⟩,
  ⟨3692329,3962968⟩,
  ⟨3692217,3962862⟩,
  ⟨3692105,3962757⟩,
  ⟨3691992,3962652⟩,
  ⟨3691880,3962547⟩,
  ⟨3691768,3962442⟩,
  ⟨3691656,3962336⟩,
  ⟨3691544,3962231⟩,
  ⟨3691432,3962126⟩
]

theorem screenA101300Block04512_04544 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04512 screenA101300Boundary04544 screenA101300Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 4512 screenA101300Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows04544_04576 : List CellEndpoint := [
  ⟨3691320,3962021⟩,
  ⟨3691208,3961916⟩,
  ⟨3691096,3961811⟩,
  ⟨3690984,3961706⟩,
  ⟨3690873,3961601⟩,
  ⟨3690761,3961496⟩,
  ⟨3690649,3961391⟩,
  ⟨3690537,3961286⟩,
  ⟨3690425,3961181⟩,
  ⟨3690313,3961076⟩,
  ⟨3690202,3960972⟩,
  ⟨3690090,3960867⟩,
  ⟨3689978,3960762⟩,
  ⟨3689866,3960657⟩,
  ⟨3689755,3960552⟩,
  ⟨3689643,3960448⟩,
  ⟨3689531,3960343⟩,
  ⟨3689420,3960238⟩,
  ⟨3689308,3960133⟩,
  ⟨3689197,3960029⟩,
  ⟨3689085,3959924⟩,
  ⟨3688973,3959819⟩,
  ⟨3688862,3959715⟩,
  ⟨3688750,3959610⟩,
  ⟨3688639,3959506⟩,
  ⟨3688528,3959401⟩,
  ⟨3688416,3959297⟩,
  ⟨3688305,3959192⟩,
  ⟨3688193,3959088⟩,
  ⟨3688082,3958983⟩,
  ⟨3687971,3958879⟩,
  ⟨3687859,3958774⟩
]

theorem screenA101300Block04544_04576 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04544 screenA101300Boundary04576 screenA101300Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 4544 screenA101300Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows04576_04608 : List CellEndpoint := [
  ⟨3687748,3958670⟩,
  ⟨3687637,3958565⟩,
  ⟨3687525,3958461⟩,
  ⟨3687414,3958357⟩,
  ⟨3687303,3958252⟩,
  ⟨3687192,3958148⟩,
  ⟨3687081,3958044⟩,
  ⟨3686969,3957939⟩,
  ⟨3686858,3957835⟩,
  ⟨3686747,3957731⟩,
  ⟨3686636,3957627⟩,
  ⟨3686525,3957523⟩,
  ⟨3686414,3957418⟩,
  ⟨3686303,3957314⟩,
  ⟨3686192,3957210⟩,
  ⟨3686081,3957106⟩,
  ⟨3685970,3957002⟩,
  ⟨3685859,3956898⟩,
  ⟨3685748,3956794⟩,
  ⟨3685637,3956690⟩,
  ⟨3685526,3956586⟩,
  ⟨3685416,3956482⟩,
  ⟨3685305,3956378⟩,
  ⟨3685194,3956274⟩,
  ⟨3685083,3956170⟩,
  ⟨3684972,3956066⟩,
  ⟨3684862,3955962⟩,
  ⟨3684751,3955858⟩,
  ⟨3684640,3955754⟩,
  ⟨3684529,3955651⟩,
  ⟨3684419,3955547⟩,
  ⟨3684308,3955443⟩
]

theorem screenA101300Block04576_04608 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04576 screenA101300Boundary04608 screenA101300Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 4576 screenA101300Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows04096_04160 : List CellEndpoint := screenA101300Rows04096_04128++screenA101300Rows04128_04160
theorem screenA101300Block04096_04160 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04096 screenA101300Boundary04160 screenA101300Rows04096_04160 :=
  screenA101300Block04096_04128.append screenA101300Block04128_04160

def screenA101300Rows04160_04224 : List CellEndpoint := screenA101300Rows04160_04192++screenA101300Rows04192_04224
theorem screenA101300Block04160_04224 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04160 screenA101300Boundary04224 screenA101300Rows04160_04224 :=
  screenA101300Block04160_04192.append screenA101300Block04192_04224

def screenA101300Rows04096_04224 : List CellEndpoint := screenA101300Rows04096_04160++screenA101300Rows04160_04224
theorem screenA101300Block04096_04224 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04096 screenA101300Boundary04224 screenA101300Rows04096_04224 :=
  screenA101300Block04096_04160.append screenA101300Block04160_04224

def screenA101300Rows04224_04288 : List CellEndpoint := screenA101300Rows04224_04256++screenA101300Rows04256_04288
theorem screenA101300Block04224_04288 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04224 screenA101300Boundary04288 screenA101300Rows04224_04288 :=
  screenA101300Block04224_04256.append screenA101300Block04256_04288

def screenA101300Rows04288_04352 : List CellEndpoint := screenA101300Rows04288_04320++screenA101300Rows04320_04352
theorem screenA101300Block04288_04352 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04288 screenA101300Boundary04352 screenA101300Rows04288_04352 :=
  screenA101300Block04288_04320.append screenA101300Block04320_04352

def screenA101300Rows04224_04352 : List CellEndpoint := screenA101300Rows04224_04288++screenA101300Rows04288_04352
theorem screenA101300Block04224_04352 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04224 screenA101300Boundary04352 screenA101300Rows04224_04352 :=
  screenA101300Block04224_04288.append screenA101300Block04288_04352

def screenA101300Rows04096_04352 : List CellEndpoint := screenA101300Rows04096_04224++screenA101300Rows04224_04352
theorem screenA101300Block04096_04352 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04096 screenA101300Boundary04352 screenA101300Rows04096_04352 :=
  screenA101300Block04096_04224.append screenA101300Block04224_04352

def screenA101300Rows04352_04416 : List CellEndpoint := screenA101300Rows04352_04384++screenA101300Rows04384_04416
theorem screenA101300Block04352_04416 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04352 screenA101300Boundary04416 screenA101300Rows04352_04416 :=
  screenA101300Block04352_04384.append screenA101300Block04384_04416

def screenA101300Rows04416_04480 : List CellEndpoint := screenA101300Rows04416_04448++screenA101300Rows04448_04480
theorem screenA101300Block04416_04480 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04416 screenA101300Boundary04480 screenA101300Rows04416_04480 :=
  screenA101300Block04416_04448.append screenA101300Block04448_04480

def screenA101300Rows04352_04480 : List CellEndpoint := screenA101300Rows04352_04416++screenA101300Rows04416_04480
theorem screenA101300Block04352_04480 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04352 screenA101300Boundary04480 screenA101300Rows04352_04480 :=
  screenA101300Block04352_04416.append screenA101300Block04416_04480

def screenA101300Rows04480_04544 : List CellEndpoint := screenA101300Rows04480_04512++screenA101300Rows04512_04544
theorem screenA101300Block04480_04544 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04480 screenA101300Boundary04544 screenA101300Rows04480_04544 :=
  screenA101300Block04480_04512.append screenA101300Block04512_04544

def screenA101300Rows04544_04608 : List CellEndpoint := screenA101300Rows04544_04576++screenA101300Rows04576_04608
theorem screenA101300Block04544_04608 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04544 screenA101300Boundary04608 screenA101300Rows04544_04608 :=
  screenA101300Block04544_04576.append screenA101300Block04576_04608

def screenA101300Rows04480_04608 : List CellEndpoint := screenA101300Rows04480_04544++screenA101300Rows04544_04608
theorem screenA101300Block04480_04608 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04480 screenA101300Boundary04608 screenA101300Rows04480_04608 :=
  screenA101300Block04480_04544.append screenA101300Block04544_04608

def screenA101300Rows04352_04608 : List CellEndpoint := screenA101300Rows04352_04480++screenA101300Rows04480_04608
theorem screenA101300Block04352_04608 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04352 screenA101300Boundary04608 screenA101300Rows04352_04608 :=
  screenA101300Block04352_04480.append screenA101300Block04480_04608

def screenA101300Rows04096_04608 : List CellEndpoint := screenA101300Rows04096_04352++screenA101300Rows04352_04608
theorem screenA101300Block04096_04608 : GridCertificateBlock screenA101300Parameters screenA101300Boundary04096 screenA101300Boundary04608 screenA101300Rows04096_04608 :=
  screenA101300Block04096_04352.append screenA101300Block04352_04608

end V8.RealModel.ScreenGrid
