import V8Math.ScreenA121100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA121100Rows04608_04640 : List CellEndpoint := [
  ⟨3733167,4001326⟩,
  ⟨3733058,4001223⟩,
  ⟨3732949,4001120⟩,
  ⟨3732840,4001018⟩,
  ⟨3732730,4000915⟩,
  ⟨3732621,4000813⟩,
  ⟨3732512,4000710⟩,
  ⟨3732403,4000607⟩,
  ⟨3732294,4000505⟩,
  ⟨3732184,4000402⟩,
  ⟨3732075,4000300⟩,
  ⟨3731966,4000197⟩,
  ⟨3731857,4000095⟩,
  ⟨3731748,3999993⟩,
  ⟨3731639,3999890⟩,
  ⟨3731530,3999788⟩,
  ⟨3731421,3999685⟩,
  ⟨3731312,3999583⟩,
  ⟨3731203,3999481⟩,
  ⟨3731094,3999378⟩,
  ⟨3730985,3999276⟩,
  ⟨3730876,3999174⟩,
  ⟨3730767,3999071⟩,
  ⟨3730658,3998969⟩,
  ⟨3730550,3998867⟩,
  ⟨3730441,3998765⟩,
  ⟨3730332,3998663⟩,
  ⟨3730223,3998561⟩,
  ⟨3730114,3998458⟩,
  ⟨3730006,3998356⟩,
  ⟨3729897,3998254⟩,
  ⟨3729788,3998152⟩
]

theorem screenA121100Block04608_04640 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04608 screenA121100Boundary04640 screenA121100Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 4608 screenA121100Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows04640_04672 : List CellEndpoint := [
  ⟨3729680,3998050⟩,
  ⟨3729571,3997948⟩,
  ⟨3729462,3997846⟩,
  ⟨3729354,3997744⟩,
  ⟨3729245,3997642⟩,
  ⟨3729137,3997540⟩,
  ⟨3729028,3997438⟩,
  ⟨3728920,3997336⟩,
  ⟨3728811,3997234⟩,
  ⟨3728702,3997132⟩,
  ⟨3728594,3997030⟩,
  ⟨3728486,3996929⟩,
  ⟨3728377,3996827⟩,
  ⟨3728269,3996725⟩,
  ⟨3728160,3996623⟩,
  ⟨3728052,3996521⟩,
  ⟨3727944,3996420⟩,
  ⟨3727835,3996318⟩,
  ⟨3727727,3996216⟩,
  ⟨3727619,3996115⟩,
  ⟨3727510,3996013⟩,
  ⟨3727402,3995911⟩,
  ⟨3727294,3995810⟩,
  ⟨3727186,3995708⟩,
  ⟨3727078,3995606⟩,
  ⟨3726969,3995505⟩,
  ⟨3726861,3995403⟩,
  ⟨3726753,3995302⟩,
  ⟨3726645,3995200⟩,
  ⟨3726537,3995099⟩,
  ⟨3726429,3994997⟩,
  ⟨3726321,3994896⟩
]

theorem screenA121100Block04640_04672 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04640 screenA121100Boundary04672 screenA121100Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 4640 screenA121100Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows04672_04704 : List CellEndpoint := [
  ⟨3726213,3994794⟩,
  ⟨3726105,3994693⟩,
  ⟨3725997,3994592⟩,
  ⟨3725889,3994490⟩,
  ⟨3725781,3994389⟩,
  ⟨3725673,3994288⟩,
  ⟨3725565,3994186⟩,
  ⟨3725457,3994085⟩,
  ⟨3725349,3993984⟩,
  ⟨3725242,3993882⟩,
  ⟨3725134,3993781⟩,
  ⟨3725026,3993680⟩,
  ⟨3724918,3993579⟩,
  ⟨3724810,3993478⟩,
  ⟨3724703,3993376⟩,
  ⟨3724595,3993275⟩,
  ⟨3724487,3993174⟩,
  ⟨3724380,3993073⟩,
  ⟨3724272,3992972⟩,
  ⟨3724164,3992871⟩,
  ⟨3724057,3992770⟩,
  ⟨3723949,3992669⟩,
  ⟨3723841,3992568⟩,
  ⟨3723734,3992467⟩,
  ⟨3723626,3992366⟩,
  ⟨3723519,3992265⟩,
  ⟨3723411,3992164⟩,
  ⟨3723304,3992063⟩,
  ⟨3723196,3991962⟩,
  ⟨3723089,3991861⟩,
  ⟨3722981,3991760⟩,
  ⟨3722874,3991659⟩
]

theorem screenA121100Block04672_04704 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04672 screenA121100Boundary04704 screenA121100Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 4672 screenA121100Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows04704_04736 : List CellEndpoint := [
  ⟨3722767,3991559⟩,
  ⟨3722659,3991458⟩,
  ⟨3722552,3991357⟩,
  ⟨3722445,3991256⟩,
  ⟨3722337,3991156⟩,
  ⟨3722230,3991055⟩,
  ⟨3722123,3990954⟩,
  ⟨3722016,3990853⟩,
  ⟨3721908,3990753⟩,
  ⟨3721801,3990652⟩,
  ⟨3721694,3990552⟩,
  ⟨3721587,3990451⟩,
  ⟨3721480,3990350⟩,
  ⟨3721373,3990250⟩,
  ⟨3721266,3990149⟩,
  ⟨3721158,3990049⟩,
  ⟨3721051,3989948⟩,
  ⟨3720944,3989848⟩,
  ⟨3720837,3989747⟩,
  ⟨3720730,3989647⟩,
  ⟨3720623,3989546⟩,
  ⟨3720516,3989446⟩,
  ⟨3720409,3989345⟩,
  ⟨3720302,3989245⟩,
  ⟨3720196,3989145⟩,
  ⟨3720089,3989044⟩,
  ⟨3719982,3988944⟩,
  ⟨3719875,3988844⟩,
  ⟨3719768,3988743⟩,
  ⟨3719661,3988643⟩,
  ⟨3719555,3988543⟩,
  ⟨3719448,3988443⟩
]

theorem screenA121100Block04704_04736 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04704 screenA121100Boundary04736 screenA121100Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 4704 screenA121100Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows04736_04768 : List CellEndpoint := [
  ⟨3719341,3988343⟩,
  ⟨3719234,3988242⟩,
  ⟨3719128,3988142⟩,
  ⟨3719021,3988042⟩,
  ⟨3718914,3987942⟩,
  ⟨3718808,3987842⟩,
  ⟨3718701,3987742⟩,
  ⟨3718594,3987642⟩,
  ⟨3718488,3987542⟩,
  ⟨3718381,3987441⟩,
  ⟨3718275,3987341⟩,
  ⟨3718168,3987241⟩,
  ⟨3718062,3987141⟩,
  ⟨3717955,3987041⟩,
  ⟨3717849,3986942⟩,
  ⟨3717742,3986842⟩,
  ⟨3717636,3986742⟩,
  ⟨3717529,3986642⟩,
  ⟨3717423,3986542⟩,
  ⟨3717317,3986442⟩,
  ⟨3717210,3986342⟩,
  ⟨3717104,3986242⟩,
  ⟨3716998,3986143⟩,
  ⟨3716891,3986043⟩,
  ⟨3716785,3985943⟩,
  ⟨3716679,3985843⟩,
  ⟨3716573,3985744⟩,
  ⟨3716466,3985644⟩,
  ⟨3716360,3985544⟩,
  ⟨3716254,3985445⟩,
  ⟨3716148,3985345⟩,
  ⟨3716042,3985245⟩
]

theorem screenA121100Block04736_04768 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04736 screenA121100Boundary04768 screenA121100Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 4736 screenA121100Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows04768_04800 : List CellEndpoint := [
  ⟨3715935,3985146⟩,
  ⟨3715829,3985046⟩,
  ⟨3715723,3984947⟩,
  ⟨3715617,3984847⟩,
  ⟨3715511,3984747⟩,
  ⟨3715405,3984648⟩,
  ⟨3715299,3984548⟩,
  ⟨3715193,3984449⟩,
  ⟨3715087,3984349⟩,
  ⟨3714981,3984250⟩,
  ⟨3714875,3984151⟩,
  ⟨3714769,3984051⟩,
  ⟨3714664,3983952⟩,
  ⟨3714558,3983852⟩,
  ⟨3714452,3983753⟩,
  ⟨3714346,3983654⟩,
  ⟨3714240,3983554⟩,
  ⟨3714134,3983455⟩,
  ⟨3714029,3983356⟩,
  ⟨3713923,3983257⟩,
  ⟨3713817,3983157⟩,
  ⟨3713711,3983058⟩,
  ⟨3713606,3982959⟩,
  ⟨3713500,3982860⟩,
  ⟨3713394,3982761⟩,
  ⟨3713289,3982661⟩,
  ⟨3713183,3982562⟩,
  ⟨3713078,3982463⟩,
  ⟨3712972,3982364⟩,
  ⟨3712866,3982265⟩,
  ⟨3712761,3982166⟩,
  ⟨3712655,3982067⟩
]

theorem screenA121100Block04768_04800 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04768 screenA121100Boundary04800 screenA121100Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 4768 screenA121100Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows04800_04832 : List CellEndpoint := [
  ⟨3712550,3981968⟩,
  ⟨3712444,3981869⟩,
  ⟨3712339,3981770⟩,
  ⟨3712234,3981671⟩,
  ⟨3712128,3981572⟩,
  ⟨3712023,3981473⟩,
  ⟨3711917,3981374⟩,
  ⟨3711812,3981275⟩,
  ⟨3711707,3981177⟩,
  ⟨3711601,3981078⟩,
  ⟨3711496,3980979⟩,
  ⟨3711391,3980880⟩,
  ⟨3711285,3980781⟩,
  ⟨3711180,3980682⟩,
  ⟨3711075,3980584⟩,
  ⟨3710970,3980485⟩,
  ⟨3710864,3980386⟩,
  ⟨3710759,3980288⟩,
  ⟨3710654,3980189⟩,
  ⟨3710549,3980090⟩,
  ⟨3710444,3979992⟩,
  ⟨3710339,3979893⟩,
  ⟨3710234,3979794⟩,
  ⟨3710129,3979696⟩,
  ⟨3710024,3979597⟩,
  ⟨3709919,3979499⟩,
  ⟨3709814,3979400⟩,
  ⟨3709709,3979301⟩,
  ⟨3709604,3979203⟩,
  ⟨3709499,3979104⟩,
  ⟨3709394,3979006⟩,
  ⟨3709289,3978908⟩
]

theorem screenA121100Block04800_04832 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04800 screenA121100Boundary04832 screenA121100Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 4800 screenA121100Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows04832_04864 : List CellEndpoint := [
  ⟨3709184,3978809⟩,
  ⟨3709079,3978711⟩,
  ⟨3708974,3978612⟩,
  ⟨3708869,3978514⟩,
  ⟨3708765,3978416⟩,
  ⟨3708660,3978317⟩,
  ⟨3708555,3978219⟩,
  ⟨3708450,3978121⟩,
  ⟨3708345,3978022⟩,
  ⟨3708241,3977924⟩,
  ⟨3708136,3977826⟩,
  ⟨3708031,3977728⟩,
  ⟨3707927,3977629⟩,
  ⟨3707822,3977531⟩,
  ⟨3707717,3977433⟩,
  ⟨3707613,3977335⟩,
  ⟨3707508,3977237⟩,
  ⟨3707404,3977139⟩,
  ⟨3707299,3977040⟩,
  ⟨3707195,3976942⟩,
  ⟨3707090,3976844⟩,
  ⟨3706986,3976746⟩,
  ⟨3706881,3976648⟩,
  ⟨3706777,3976550⟩,
  ⟨3706672,3976452⟩,
  ⟨3706568,3976354⟩,
  ⟨3706463,3976256⟩,
  ⟨3706359,3976158⟩,
  ⟨3706255,3976060⟩,
  ⟨3706150,3975962⟩,
  ⟨3706046,3975865⟩,
  ⟨3705942,3975767⟩
]

theorem screenA121100Block04832_04864 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04832 screenA121100Boundary04864 screenA121100Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 4832 screenA121100Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows04864_04896 : List CellEndpoint := [
  ⟨3705837,3975669⟩,
  ⟨3705733,3975571⟩,
  ⟨3705629,3975473⟩,
  ⟨3705525,3975375⟩,
  ⟨3705420,3975278⟩,
  ⟨3705316,3975180⟩,
  ⟨3705212,3975082⟩,
  ⟨3705108,3974984⟩,
  ⟨3705004,3974887⟩,
  ⟨3704900,3974789⟩,
  ⟨3704795,3974691⟩,
  ⟨3704691,3974594⟩,
  ⟨3704587,3974496⟩,
  ⟨3704483,3974398⟩,
  ⟨3704379,3974301⟩,
  ⟨3704275,3974203⟩,
  ⟨3704171,3974106⟩,
  ⟨3704067,3974008⟩,
  ⟨3703963,3973911⟩,
  ⟨3703859,3973813⟩,
  ⟨3703755,3973716⟩,
  ⟨3703652,3973618⟩,
  ⟨3703548,3973521⟩,
  ⟨3703444,3973423⟩,
  ⟨3703340,3973326⟩,
  ⟨3703236,3973228⟩,
  ⟨3703132,3973131⟩,
  ⟨3703029,3973034⟩,
  ⟨3702925,3972936⟩,
  ⟨3702821,3972839⟩,
  ⟨3702717,3972742⟩,
  ⟨3702614,3972644⟩
]

theorem screenA121100Block04864_04896 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04864 screenA121100Boundary04896 screenA121100Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 4864 screenA121100Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows04896_04928 : List CellEndpoint := [
  ⟨3702510,3972547⟩,
  ⟨3702406,3972450⟩,
  ⟨3702303,3972352⟩,
  ⟨3702199,3972255⟩,
  ⟨3702095,3972158⟩,
  ⟨3701992,3972061⟩,
  ⟨3701888,3971964⟩,
  ⟨3701785,3971866⟩,
  ⟨3701681,3971769⟩,
  ⟨3701577,3971672⟩,
  ⟨3701474,3971575⟩,
  ⟨3701370,3971478⟩,
  ⟨3701267,3971381⟩,
  ⟨3701164,3971284⟩,
  ⟨3701060,3971187⟩,
  ⟨3700957,3971090⟩,
  ⟨3700853,3970993⟩,
  ⟨3700750,3970896⟩,
  ⟨3700647,3970799⟩,
  ⟨3700543,3970702⟩,
  ⟨3700440,3970605⟩,
  ⟨3700337,3970508⟩,
  ⟨3700233,3970411⟩,
  ⟨3700130,3970314⟩,
  ⟨3700027,3970217⟩,
  ⟨3699923,3970121⟩,
  ⟨3699820,3970024⟩,
  ⟨3699717,3969927⟩,
  ⟨3699614,3969830⟩,
  ⟨3699511,3969733⟩,
  ⟨3699408,3969637⟩,
  ⟨3699304,3969540⟩
]

theorem screenA121100Block04896_04928 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04896 screenA121100Boundary04928 screenA121100Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 4896 screenA121100Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows04928_04960 : List CellEndpoint := [
  ⟨3699201,3969443⟩,
  ⟨3699098,3969347⟩,
  ⟨3698995,3969250⟩,
  ⟨3698892,3969153⟩,
  ⟨3698789,3969057⟩,
  ⟨3698686,3968960⟩,
  ⟨3698583,3968863⟩,
  ⟨3698480,3968767⟩,
  ⟨3698377,3968670⟩,
  ⟨3698274,3968574⟩,
  ⟨3698171,3968477⟩,
  ⟨3698068,3968380⟩,
  ⟨3697965,3968284⟩,
  ⟨3697863,3968187⟩,
  ⟨3697760,3968091⟩,
  ⟨3697657,3967995⟩,
  ⟨3697554,3967898⟩,
  ⟨3697451,3967802⟩,
  ⟨3697348,3967705⟩,
  ⟨3697246,3967609⟩,
  ⟨3697143,3967513⟩,
  ⟨3697040,3967416⟩,
  ⟨3696937,3967320⟩,
  ⟨3696835,3967224⟩,
  ⟨3696732,3967127⟩,
  ⟨3696629,3967031⟩,
  ⟨3696527,3966935⟩,
  ⟨3696424,3966838⟩,
  ⟨3696322,3966742⟩,
  ⟨3696219,3966646⟩,
  ⟨3696116,3966550⟩,
  ⟨3696014,3966454⟩
]

theorem screenA121100Block04928_04960 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04928 screenA121100Boundary04960 screenA121100Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 4928 screenA121100Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows04960_04992 : List CellEndpoint := [
  ⟨3695911,3966357⟩,
  ⟨3695809,3966261⟩,
  ⟨3695706,3966165⟩,
  ⟨3695604,3966069⟩,
  ⟨3695501,3965973⟩,
  ⟨3695399,3965877⟩,
  ⟨3695297,3965781⟩,
  ⟨3695194,3965685⟩,
  ⟨3695092,3965589⟩,
  ⟨3694989,3965493⟩,
  ⟨3694887,3965397⟩,
  ⟨3694785,3965301⟩,
  ⟨3694682,3965205⟩,
  ⟨3694580,3965109⟩,
  ⟨3694478,3965013⟩,
  ⟨3694376,3964917⟩,
  ⟨3694273,3964821⟩,
  ⟨3694171,3964725⟩,
  ⟨3694069,3964629⟩,
  ⟨3693967,3964534⟩,
  ⟨3693865,3964438⟩,
  ⟨3693763,3964342⟩,
  ⟨3693660,3964246⟩,
  ⟨3693558,3964150⟩,
  ⟨3693456,3964055⟩,
  ⟨3693354,3963959⟩,
  ⟨3693252,3963863⟩,
  ⟨3693150,3963768⟩,
  ⟨3693048,3963672⟩,
  ⟨3692946,3963576⟩,
  ⟨3692844,3963481⟩,
  ⟨3692742,3963385⟩
]

theorem screenA121100Block04960_04992 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04960 screenA121100Boundary04992 screenA121100Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 4960 screenA121100Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows04992_05024 : List CellEndpoint := [
  ⟨3692640,3963289⟩,
  ⟨3692538,3963194⟩,
  ⟨3692436,3963098⟩,
  ⟨3692334,3963003⟩,
  ⟨3692232,3962907⟩,
  ⟨3692131,3962812⟩,
  ⟨3692029,3962716⟩,
  ⟨3691927,3962621⟩,
  ⟨3691825,3962525⟩,
  ⟨3691723,3962430⟩,
  ⟨3691621,3962334⟩,
  ⟨3691520,3962239⟩,
  ⟨3691418,3962143⟩,
  ⟨3691316,3962048⟩,
  ⟨3691215,3961953⟩,
  ⟨3691113,3961857⟩,
  ⟨3691011,3961762⟩,
  ⟨3690909,3961667⟩,
  ⟨3690808,3961571⟩,
  ⟨3690706,3961476⟩,
  ⟨3690605,3961381⟩,
  ⟨3690503,3961285⟩,
  ⟨3690401,3961190⟩,
  ⟨3690300,3961095⟩,
  ⟨3690198,3961000⟩,
  ⟨3690097,3960905⟩,
  ⟨3689995,3960809⟩,
  ⟨3689894,3960714⟩,
  ⟨3689792,3960619⟩,
  ⟨3689691,3960524⟩,
  ⟨3689590,3960429⟩,
  ⟨3689488,3960334⟩
]

theorem screenA121100Block04992_05024 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04992 screenA121100Boundary05024 screenA121100Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 4992 screenA121100Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows05024_05056 : List CellEndpoint := [
  ⟨3689387,3960239⟩,
  ⟨3689285,3960144⟩,
  ⟨3689184,3960049⟩,
  ⟨3689083,3959954⟩,
  ⟨3688981,3959859⟩,
  ⟨3688880,3959764⟩,
  ⟨3688779,3959669⟩,
  ⟨3688677,3959574⟩,
  ⟨3688576,3959479⟩,
  ⟨3688475,3959384⟩,
  ⟨3688374,3959289⟩,
  ⟨3688273,3959194⟩,
  ⟨3688171,3959099⟩,
  ⟨3688070,3959004⟩,
  ⟨3687969,3958909⟩,
  ⟨3687868,3958815⟩,
  ⟨3687767,3958720⟩,
  ⟨3687666,3958625⟩,
  ⟨3687565,3958530⟩,
  ⟨3687464,3958436⟩,
  ⟨3687363,3958341⟩,
  ⟨3687262,3958246⟩,
  ⟨3687161,3958151⟩,
  ⟨3687060,3958057⟩,
  ⟨3686959,3957962⟩,
  ⟨3686858,3957867⟩,
  ⟨3686757,3957773⟩,
  ⟨3686656,3957678⟩,
  ⟨3686555,3957584⟩,
  ⟨3686454,3957489⟩,
  ⟨3686353,3957394⟩,
  ⟨3686252,3957300⟩
]

theorem screenA121100Block05024_05056 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05024 screenA121100Boundary05056 screenA121100Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 5024 screenA121100Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows05056_05088 : List CellEndpoint := [
  ⟨3686151,3957205⟩,
  ⟨3686051,3957111⟩,
  ⟨3685950,3957016⟩,
  ⟨3685849,3956922⟩,
  ⟨3685748,3956827⟩,
  ⟨3685648,3956733⟩,
  ⟨3685547,3956638⟩,
  ⟨3685446,3956544⟩,
  ⟨3685345,3956450⟩,
  ⟨3685245,3956355⟩,
  ⟨3685144,3956261⟩,
  ⟨3685043,3956167⟩,
  ⟨3684943,3956072⟩,
  ⟨3684842,3955978⟩,
  ⟨3684742,3955884⟩,
  ⟨3684641,3955789⟩,
  ⟨3684541,3955695⟩,
  ⟨3684440,3955601⟩,
  ⟨3684339,3955507⟩,
  ⟨3684239,3955412⟩,
  ⟨3684138,3955318⟩,
  ⟨3684038,3955224⟩,
  ⟨3683938,3955130⟩,
  ⟨3683837,3955036⟩,
  ⟨3683737,3954942⟩,
  ⟨3683636,3954847⟩,
  ⟨3683536,3954753⟩,
  ⟨3683436,3954659⟩,
  ⟨3683335,3954565⟩,
  ⟨3683235,3954471⟩,
  ⟨3683135,3954377⟩,
  ⟨3683034,3954283⟩
]

theorem screenA121100Block05056_05088 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05056 screenA121100Boundary05088 screenA121100Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 5056 screenA121100Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows05088_05120 : List CellEndpoint := [
  ⟨3682934,3954189⟩,
  ⟨3682834,3954095⟩,
  ⟨3682733,3954001⟩,
  ⟨3682633,3953907⟩,
  ⟨3682533,3953813⟩,
  ⟨3682433,3953719⟩,
  ⟨3682333,3953625⟩,
  ⟨3682232,3953531⟩,
  ⟨3682132,3953438⟩,
  ⟨3682032,3953344⟩,
  ⟨3681932,3953250⟩,
  ⟨3681832,3953156⟩,
  ⟨3681732,3953062⟩,
  ⟨3681632,3952968⟩,
  ⟨3681532,3952875⟩,
  ⟨3681432,3952781⟩,
  ⟨3681332,3952687⟩,
  ⟨3681232,3952593⟩,
  ⟨3681132,3952500⟩,
  ⟨3681032,3952406⟩,
  ⟨3680932,3952312⟩,
  ⟨3680832,3952219⟩,
  ⟨3680732,3952125⟩,
  ⟨3680632,3952031⟩,
  ⟨3680532,3951938⟩,
  ⟨3680433,3951844⟩,
  ⟨3680333,3951751⟩,
  ⟨3680233,3951657⟩,
  ⟨3680133,3951564⟩,
  ⟨3680033,3951470⟩,
  ⟨3679933,3951377⟩,
  ⟨3679834,3951283⟩
]

theorem screenA121100Block05088_05120 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05088 screenA121100Boundary05120 screenA121100Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 5088 screenA121100Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows04608_04672 : List CellEndpoint := screenA121100Rows04608_04640++screenA121100Rows04640_04672
theorem screenA121100Block04608_04672 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04608 screenA121100Boundary04672 screenA121100Rows04608_04672 :=
  screenA121100Block04608_04640.append screenA121100Block04640_04672

def screenA121100Rows04672_04736 : List CellEndpoint := screenA121100Rows04672_04704++screenA121100Rows04704_04736
theorem screenA121100Block04672_04736 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04672 screenA121100Boundary04736 screenA121100Rows04672_04736 :=
  screenA121100Block04672_04704.append screenA121100Block04704_04736

def screenA121100Rows04608_04736 : List CellEndpoint := screenA121100Rows04608_04672++screenA121100Rows04672_04736
theorem screenA121100Block04608_04736 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04608 screenA121100Boundary04736 screenA121100Rows04608_04736 :=
  screenA121100Block04608_04672.append screenA121100Block04672_04736

def screenA121100Rows04736_04800 : List CellEndpoint := screenA121100Rows04736_04768++screenA121100Rows04768_04800
theorem screenA121100Block04736_04800 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04736 screenA121100Boundary04800 screenA121100Rows04736_04800 :=
  screenA121100Block04736_04768.append screenA121100Block04768_04800

def screenA121100Rows04800_04864 : List CellEndpoint := screenA121100Rows04800_04832++screenA121100Rows04832_04864
theorem screenA121100Block04800_04864 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04800 screenA121100Boundary04864 screenA121100Rows04800_04864 :=
  screenA121100Block04800_04832.append screenA121100Block04832_04864

def screenA121100Rows04736_04864 : List CellEndpoint := screenA121100Rows04736_04800++screenA121100Rows04800_04864
theorem screenA121100Block04736_04864 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04736 screenA121100Boundary04864 screenA121100Rows04736_04864 :=
  screenA121100Block04736_04800.append screenA121100Block04800_04864

def screenA121100Rows04608_04864 : List CellEndpoint := screenA121100Rows04608_04736++screenA121100Rows04736_04864
theorem screenA121100Block04608_04864 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04608 screenA121100Boundary04864 screenA121100Rows04608_04864 :=
  screenA121100Block04608_04736.append screenA121100Block04736_04864

def screenA121100Rows04864_04928 : List CellEndpoint := screenA121100Rows04864_04896++screenA121100Rows04896_04928
theorem screenA121100Block04864_04928 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04864 screenA121100Boundary04928 screenA121100Rows04864_04928 :=
  screenA121100Block04864_04896.append screenA121100Block04896_04928

def screenA121100Rows04928_04992 : List CellEndpoint := screenA121100Rows04928_04960++screenA121100Rows04960_04992
theorem screenA121100Block04928_04992 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04928 screenA121100Boundary04992 screenA121100Rows04928_04992 :=
  screenA121100Block04928_04960.append screenA121100Block04960_04992

def screenA121100Rows04864_04992 : List CellEndpoint := screenA121100Rows04864_04928++screenA121100Rows04928_04992
theorem screenA121100Block04864_04992 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04864 screenA121100Boundary04992 screenA121100Rows04864_04992 :=
  screenA121100Block04864_04928.append screenA121100Block04928_04992

def screenA121100Rows04992_05056 : List CellEndpoint := screenA121100Rows04992_05024++screenA121100Rows05024_05056
theorem screenA121100Block04992_05056 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04992 screenA121100Boundary05056 screenA121100Rows04992_05056 :=
  screenA121100Block04992_05024.append screenA121100Block05024_05056

def screenA121100Rows05056_05120 : List CellEndpoint := screenA121100Rows05056_05088++screenA121100Rows05088_05120
theorem screenA121100Block05056_05120 : GridCertificateBlock screenA121100Parameters screenA121100Boundary05056 screenA121100Boundary05120 screenA121100Rows05056_05120 :=
  screenA121100Block05056_05088.append screenA121100Block05088_05120

def screenA121100Rows04992_05120 : List CellEndpoint := screenA121100Rows04992_05056++screenA121100Rows05056_05120
theorem screenA121100Block04992_05120 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04992 screenA121100Boundary05120 screenA121100Rows04992_05120 :=
  screenA121100Block04992_05056.append screenA121100Block05056_05120

def screenA121100Rows04864_05120 : List CellEndpoint := screenA121100Rows04864_04992++screenA121100Rows04992_05120
theorem screenA121100Block04864_05120 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04864 screenA121100Boundary05120 screenA121100Rows04864_05120 :=
  screenA121100Block04864_04992.append screenA121100Block04992_05120

def screenA121100Rows04608_05120 : List CellEndpoint := screenA121100Rows04608_04864++screenA121100Rows04864_05120
theorem screenA121100Block04608_05120 : GridCertificateBlock screenA121100Parameters screenA121100Boundary04608 screenA121100Boundary05120 screenA121100Rows04608_05120 :=
  screenA121100Block04608_04864.append screenA121100Block04864_05120

end V8.RealModel.ScreenGrid
