import V8Math.ScreenA109300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA109300Rows02560_02592 : List CellEndpoint := [
  ⟨3991793,4245188⟩,
  ⟨3991608,4245013⟩,
  ⟨3991423,4244838⟩,
  ⟨3991238,4244663⟩,
  ⟨3991053,4244488⟩,
  ⟨3990868,4244313⟩,
  ⟨3990684,4244138⟩,
  ⟨3990499,4243963⟩,
  ⟨3990314,4243789⟩,
  ⟨3990130,4243614⟩,
  ⟨3989945,4243439⟩,
  ⟨3989761,4243265⟩,
  ⟨3989576,4243090⟩,
  ⟨3989392,4242916⟩,
  ⟨3989208,4242742⟩,
  ⟨3989023,4242567⟩,
  ⟨3988839,4242393⟩,
  ⟨3988655,4242219⟩,
  ⟨3988471,4242045⟩,
  ⟨3988287,4241871⟩,
  ⟨3988103,4241697⟩,
  ⟨3987919,4241523⟩,
  ⟨3987736,4241349⟩,
  ⟨3987552,4241175⟩,
  ⟨3987368,4241001⟩,
  ⟨3987185,4240828⟩,
  ⟨3987001,4240654⟩,
  ⟨3986818,4240481⟩,
  ⟨3986634,4240307⟩,
  ⟨3986451,4240134⟩,
  ⟨3986268,4239960⟩,
  ⟨3986084,4239787⟩
]

theorem screenA109300Block02560_02592 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02560 screenA109300Boundary02592 screenA109300Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 2560 screenA109300Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows02592_02624 : List CellEndpoint := [
  ⟨3985901,4239614⟩,
  ⟨3985718,4239441⟩,
  ⟨3985535,4239268⟩,
  ⟨3985352,4239094⟩,
  ⟨3985169,4238921⟩,
  ⟨3984986,4238748⟩,
  ⟨3984804,4238576⟩,
  ⟨3984621,4238403⟩,
  ⟨3984438,4238230⟩,
  ⟨3984256,4238057⟩,
  ⟨3984073,4237885⟩,
  ⟨3983891,4237712⟩,
  ⟨3983708,4237540⟩,
  ⟨3983526,4237367⟩,
  ⟨3983344,4237195⟩,
  ⟨3983162,4237022⟩,
  ⟨3982979,4236850⟩,
  ⟨3982797,4236678⟩,
  ⟨3982615,4236506⟩,
  ⟨3982433,4236334⟩,
  ⟨3982251,4236161⟩,
  ⟨3982070,4235989⟩,
  ⟨3981888,4235818⟩,
  ⟨3981706,4235646⟩,
  ⟨3981525,4235474⟩,
  ⟨3981343,4235302⟩,
  ⟨3981161,4235130⟩,
  ⟨3980980,4234959⟩,
  ⟨3980799,4234787⟩,
  ⟨3980617,4234616⟩,
  ⟨3980436,4234444⟩,
  ⟨3980255,4234273⟩
]

theorem screenA109300Block02592_02624 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02592 screenA109300Boundary02624 screenA109300Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 2592 screenA109300Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows02624_02656 : List CellEndpoint := [
  ⟨3980074,4234102⟩,
  ⟨3979892,4233930⟩,
  ⟨3979711,4233759⟩,
  ⟨3979530,4233588⟩,
  ⟨3979350,4233417⟩,
  ⟨3979169,4233246⟩,
  ⟨3978988,4233075⟩,
  ⟨3978807,4232904⟩,
  ⟨3978627,4232733⟩,
  ⟨3978446,4232562⟩,
  ⟨3978265,4232391⟩,
  ⟨3978085,4232221⟩,
  ⟨3977905,4232050⟩,
  ⟨3977724,4231879⟩,
  ⟨3977544,4231709⟩,
  ⟨3977364,4231538⟩,
  ⟨3977183,4231368⟩,
  ⟨3977003,4231198⟩,
  ⟨3976823,4231027⟩,
  ⟨3976643,4230857⟩,
  ⟨3976463,4230687⟩,
  ⟨3976284,4230517⟩,
  ⟨3976104,4230347⟩,
  ⟨3975924,4230177⟩,
  ⟨3975744,4230007⟩,
  ⟨3975565,4229837⟩,
  ⟨3975385,4229667⟩,
  ⟨3975206,4229498⟩,
  ⟨3975026,4229328⟩,
  ⟨3974847,4229158⟩,
  ⟨3974667,4228989⟩,
  ⟨3974488,4228819⟩
]

theorem screenA109300Block02624_02656 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02624 screenA109300Boundary02656 screenA109300Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 2624 screenA109300Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows02656_02688 : List CellEndpoint := [
  ⟨3974309,4228650⟩,
  ⟨3974130,4228480⟩,
  ⟨3973951,4228311⟩,
  ⟨3973772,4228142⟩,
  ⟨3973593,4227972⟩,
  ⟨3973414,4227803⟩,
  ⟨3973235,4227634⟩,
  ⟨3973056,4227465⟩,
  ⟨3972877,4227296⟩,
  ⟨3972699,4227127⟩,
  ⟨3972520,4226958⟩,
  ⟨3972342,4226789⟩,
  ⟨3972163,4226620⟩,
  ⟨3971985,4226452⟩,
  ⟨3971806,4226283⟩,
  ⟨3971628,4226114⟩,
  ⟨3971450,4225946⟩,
  ⟨3971272,4225777⟩,
  ⟨3971094,4225609⟩,
  ⟨3970915,4225441⟩,
  ⟨3970737,4225272⟩,
  ⟨3970559,4225104⟩,
  ⟨3970382,4224936⟩,
  ⟨3970204,4224768⟩,
  ⟨3970026,4224599⟩,
  ⟨3969848,4224431⟩,
  ⟨3969671,4224263⟩,
  ⟨3969493,4224095⟩,
  ⟨3969315,4223928⟩,
  ⟨3969138,4223760⟩,
  ⟨3968961,4223592⟩,
  ⟨3968783,4223424⟩
]

theorem screenA109300Block02656_02688 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02656 screenA109300Boundary02688 screenA109300Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 2656 screenA109300Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows02688_02720 : List CellEndpoint := [
  ⟨3968606,4223257⟩,
  ⟨3968429,4223089⟩,
  ⟨3968252,4222922⟩,
  ⟨3968074,4222754⟩,
  ⟨3967897,4222587⟩,
  ⟨3967720,4222419⟩,
  ⟨3967543,4222252⟩,
  ⟨3967366,4222085⟩,
  ⟨3967190,4221918⟩,
  ⟨3967013,4221750⟩,
  ⟨3966836,4221583⟩,
  ⟨3966659,4221416⟩,
  ⟨3966483,4221249⟩,
  ⟨3966306,4221082⟩,
  ⟨3966130,4220915⟩,
  ⟨3965953,4220749⟩,
  ⟨3965777,4220582⟩,
  ⟨3965601,4220415⟩,
  ⟨3965425,4220249⟩,
  ⟨3965248,4220082⟩,
  ⟨3965072,4219915⟩,
  ⟨3964896,4219749⟩,
  ⟨3964720,4219583⟩,
  ⟨3964544,4219416⟩,
  ⟨3964368,4219250⟩,
  ⟨3964192,4219084⟩,
  ⟨3964017,4218917⟩,
  ⟨3963841,4218751⟩,
  ⟨3963665,4218585⟩,
  ⟨3963490,4218419⟩,
  ⟨3963314,4218253⟩,
  ⟨3963139,4218087⟩
]

theorem screenA109300Block02688_02720 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02688 screenA109300Boundary02720 screenA109300Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 2688 screenA109300Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows02720_02752 : List CellEndpoint := [
  ⟨3962963,4217921⟩,
  ⟨3962788,4217756⟩,
  ⟨3962612,4217590⟩,
  ⟨3962437,4217424⟩,
  ⟨3962262,4217258⟩,
  ⟨3962087,4217093⟩,
  ⟨3961912,4216927⟩,
  ⟨3961737,4216762⟩,
  ⟨3961562,4216596⟩,
  ⟨3961387,4216431⟩,
  ⟨3961212,4216266⟩,
  ⟨3961037,4216100⟩,
  ⟨3960862,4215935⟩,
  ⟨3960688,4215770⟩,
  ⟨3960513,4215605⟩,
  ⟨3960338,4215440⟩,
  ⟨3960164,4215275⟩,
  ⟨3959989,4215110⟩,
  ⟨3959815,4214945⟩,
  ⟨3959641,4214780⟩,
  ⟨3959466,4214616⟩,
  ⟨3959292,4214451⟩,
  ⟨3959118,4214286⟩,
  ⟨3958944,4214122⟩,
  ⟨3958770,4213957⟩,
  ⟨3958596,4213793⟩,
  ⟨3958422,4213628⟩,
  ⟨3958248,4213464⟩,
  ⟨3958074,4213299⟩,
  ⟨3957900,4213135⟩,
  ⟨3957726,4212971⟩,
  ⟨3957553,4212807⟩
]

theorem screenA109300Block02720_02752 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02720 screenA109300Boundary02752 screenA109300Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 2720 screenA109300Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows02752_02784 : List CellEndpoint := [
  ⟨3957379,4212643⟩,
  ⟨3957206,4212478⟩,
  ⟨3957032,4212314⟩,
  ⟨3956859,4212150⟩,
  ⟨3956685,4211987⟩,
  ⟨3956512,4211823⟩,
  ⟨3956339,4211659⟩,
  ⟨3956165,4211495⟩,
  ⟨3955992,4211331⟩,
  ⟨3955819,4211168⟩,
  ⟨3955646,4211004⟩,
  ⟨3955473,4210841⟩,
  ⟨3955300,4210677⟩,
  ⟨3955127,4210514⟩,
  ⟨3954954,4210350⟩,
  ⟨3954782,4210187⟩,
  ⟨3954609,4210024⟩,
  ⟨3954436,4209861⟩,
  ⟨3954264,4209697⟩,
  ⟨3954091,4209534⟩,
  ⟨3953918,4209371⟩,
  ⟨3953746,4209208⟩,
  ⟨3953574,4209045⟩,
  ⟨3953401,4208882⟩,
  ⟨3953229,4208720⟩,
  ⟨3953057,4208557⟩,
  ⟨3952885,4208394⟩,
  ⟨3952712,4208231⟩,
  ⟨3952540,4208069⟩,
  ⟨3952368,4207906⟩,
  ⟨3952196,4207744⟩,
  ⟨3952025,4207581⟩
]

theorem screenA109300Block02752_02784 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02752 screenA109300Boundary02784 screenA109300Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 2752 screenA109300Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows02784_02816 : List CellEndpoint := [
  ⟨3951853,4207419⟩,
  ⟨3951681,4207256⟩,
  ⟨3951509,4207094⟩,
  ⟨3951338,4206932⟩,
  ⟨3951166,4206770⟩,
  ⟨3950994,4206607⟩,
  ⟨3950823,4206445⟩,
  ⟨3950651,4206283⟩,
  ⟨3950480,4206121⟩,
  ⟨3950309,4205959⟩,
  ⟨3950137,4205797⟩,
  ⟨3949966,4205636⟩,
  ⟨3949795,4205474⟩,
  ⟨3949624,4205312⟩,
  ⟨3949453,4205150⟩,
  ⟨3949282,4204989⟩,
  ⟨3949111,4204827⟩,
  ⟨3948940,4204666⟩,
  ⟨3948769,4204504⟩,
  ⟨3948598,4204343⟩,
  ⟨3948427,4204181⟩,
  ⟨3948257,4204020⟩,
  ⟨3948086,4203859⟩,
  ⟨3947915,4203697⟩,
  ⟨3947745,4203536⟩,
  ⟨3947574,4203375⟩,
  ⟨3947404,4203214⟩,
  ⟨3947234,4203053⟩,
  ⟨3947063,4202892⟩,
  ⟨3946893,4202731⟩,
  ⟨3946723,4202570⟩,
  ⟨3946553,4202410⟩
]

theorem screenA109300Block02784_02816 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02784 screenA109300Boundary02816 screenA109300Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 2784 screenA109300Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows02816_02848 : List CellEndpoint := [
  ⟨3946383,4202249⟩,
  ⟨3946213,4202088⟩,
  ⟨3946043,4201927⟩,
  ⟨3945873,4201767⟩,
  ⟨3945703,4201606⟩,
  ⟨3945533,4201446⟩,
  ⟨3945363,4201285⟩,
  ⟨3945193,4201125⟩,
  ⟨3945024,4200965⟩,
  ⟨3944854,4200804⟩,
  ⟨3944684,4200644⟩,
  ⟨3944515,4200484⟩,
  ⟨3944346,4200324⟩,
  ⟨3944176,4200164⟩,
  ⟨3944007,4200004⟩,
  ⟨3943837,4199844⟩,
  ⟨3943668,4199684⟩,
  ⟨3943499,4199524⟩,
  ⟨3943330,4199364⟩,
  ⟨3943161,4199204⟩,
  ⟨3942992,4199044⟩,
  ⟨3942823,4198885⟩,
  ⟨3942654,4198725⟩,
  ⟨3942485,4198566⟩,
  ⟨3942316,4198406⟩,
  ⟨3942147,4198247⟩,
  ⟨3941979,4198087⟩,
  ⟨3941810,4197928⟩,
  ⟨3941641,4197768⟩,
  ⟨3941473,4197609⟩,
  ⟨3941304,4197450⟩,
  ⟨3941136,4197291⟩
]

theorem screenA109300Block02816_02848 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02816 screenA109300Boundary02848 screenA109300Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 2816 screenA109300Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows02848_02880 : List CellEndpoint := [
  ⟨3940967,4197132⟩,
  ⟨3940799,4196973⟩,
  ⟨3940631,4196814⟩,
  ⟨3940463,4196655⟩,
  ⟨3940294,4196496⟩,
  ⟨3940126,4196337⟩,
  ⟨3939958,4196178⟩,
  ⟨3939790,4196019⟩,
  ⟨3939622,4195860⟩,
  ⟨3939454,4195702⟩,
  ⟨3939286,4195543⟩,
  ⟨3939119,4195385⟩,
  ⟨3938951,4195226⟩,
  ⟨3938783,4195068⟩,
  ⟨3938615,4194909⟩,
  ⟨3938448,4194751⟩,
  ⟨3938280,4194592⟩,
  ⟨3938113,4194434⟩,
  ⟨3937945,4194276⟩,
  ⟨3937778,4194118⟩,
  ⟨3937610,4193960⟩,
  ⟨3937443,4193802⟩,
  ⟨3937276,4193644⟩,
  ⟨3937109,4193486⟩,
  ⟨3936942,4193328⟩,
  ⟨3936775,4193170⟩,
  ⟨3936607,4193012⟩,
  ⟨3936440,4192854⟩,
  ⟨3936274,4192696⟩,
  ⟨3936107,4192539⟩,
  ⟨3935940,4192381⟩,
  ⟨3935773,4192224⟩
]

theorem screenA109300Block02848_02880 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02848 screenA109300Boundary02880 screenA109300Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 2848 screenA109300Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows02880_02912 : List CellEndpoint := [
  ⟨3935606,4192066⟩,
  ⟨3935440,4191909⟩,
  ⟨3935273,4191751⟩,
  ⟨3935106,4191594⟩,
  ⟨3934940,4191436⟩,
  ⟨3934773,4191279⟩,
  ⟨3934607,4191122⟩,
  ⟨3934441,4190965⟩,
  ⟨3934274,4190808⟩,
  ⟨3934108,4190650⟩,
  ⟨3933942,4190493⟩,
  ⟨3933776,4190336⟩,
  ⟨3933609,4190180⟩,
  ⟨3933443,4190023⟩,
  ⟨3933277,4189866⟩,
  ⟨3933111,4189709⟩,
  ⟨3932946,4189552⟩,
  ⟨3932780,4189396⟩,
  ⟨3932614,4189239⟩,
  ⟨3932448,4189082⟩,
  ⟨3932282,4188926⟩,
  ⟨3932117,4188769⟩,
  ⟨3931951,4188613⟩,
  ⟨3931786,4188456⟩,
  ⟨3931620,4188300⟩,
  ⟨3931455,4188144⟩,
  ⟨3931289,4187987⟩,
  ⟨3931124,4187831⟩,
  ⟨3930959,4187675⟩,
  ⟨3930793,4187519⟩,
  ⟨3930628,4187363⟩,
  ⟨3930463,4187207⟩
]

theorem screenA109300Block02880_02912 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02880 screenA109300Boundary02912 screenA109300Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 2880 screenA109300Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows02912_02944 : List CellEndpoint := [
  ⟨3930298,4187051⟩,
  ⟨3930133,4186895⟩,
  ⟨3929968,4186739⟩,
  ⟨3929803,4186583⟩,
  ⟨3929638,4186428⟩,
  ⟨3929473,4186272⟩,
  ⟨3929308,4186116⟩,
  ⟨3929144,4185961⟩,
  ⟨3928979,4185805⟩,
  ⟨3928814,4185649⟩,
  ⟨3928650,4185494⟩,
  ⟨3928485,4185338⟩,
  ⟨3928321,4185183⟩,
  ⟨3928156,4185028⟩,
  ⟨3927992,4184872⟩,
  ⟨3927827,4184717⟩,
  ⟨3927663,4184562⟩,
  ⟨3927499,4184407⟩,
  ⟨3927335,4184252⟩,
  ⟨3927170,4184097⟩,
  ⟨3927006,4183942⟩,
  ⟨3926842,4183787⟩,
  ⟨3926678,4183632⟩,
  ⟨3926514,4183477⟩,
  ⟨3926350,4183322⟩,
  ⟨3926187,4183167⟩,
  ⟨3926023,4183013⟩,
  ⟨3925859,4182858⟩,
  ⟨3925695,4182703⟩,
  ⟨3925532,4182549⟩,
  ⟨3925368,4182394⟩,
  ⟨3925205,4182240⟩
]

theorem screenA109300Block02912_02944 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02912 screenA109300Boundary02944 screenA109300Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 2912 screenA109300Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows02944_02976 : List CellEndpoint := [
  ⟨3925041,4182085⟩,
  ⟨3924878,4181931⟩,
  ⟨3924714,4181777⟩,
  ⟨3924551,4181622⟩,
  ⟨3924387,4181468⟩,
  ⟨3924224,4181314⟩,
  ⟨3924061,4181160⟩,
  ⟨3923898,4181006⟩,
  ⟨3923735,4180851⟩,
  ⟨3923572,4180697⟩,
  ⟨3923409,4180543⟩,
  ⟨3923246,4180390⟩,
  ⟨3923083,4180236⟩,
  ⟨3922920,4180082⟩,
  ⟨3922757,4179928⟩,
  ⟨3922594,4179774⟩,
  ⟨3922432,4179621⟩,
  ⟨3922269,4179467⟩,
  ⟨3922106,4179313⟩,
  ⟨3921944,4179160⟩,
  ⟨3921781,4179006⟩,
  ⟨3921619,4178853⟩,
  ⟨3921456,4178700⟩,
  ⟨3921294,4178546⟩,
  ⟨3921132,4178393⟩,
  ⟨3920969,4178240⟩,
  ⟨3920807,4178086⟩,
  ⟨3920645,4177933⟩,
  ⟨3920483,4177780⟩,
  ⟨3920321,4177627⟩,
  ⟨3920159,4177474⟩,
  ⟨3919997,4177321⟩
]

theorem screenA109300Block02944_02976 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02944 screenA109300Boundary02976 screenA109300Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 2944 screenA109300Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows02976_03008 : List CellEndpoint := [
  ⟨3919835,4177168⟩,
  ⟨3919673,4177015⟩,
  ⟨3919511,4176862⟩,
  ⟨3919349,4176709⟩,
  ⟨3919187,4176557⟩,
  ⟨3919026,4176404⟩,
  ⟨3918864,4176251⟩,
  ⟨3918703,4176099⟩,
  ⟨3918541,4175946⟩,
  ⟨3918379,4175794⟩,
  ⟨3918218,4175641⟩,
  ⟨3918057,4175489⟩,
  ⟨3917895,4175336⟩,
  ⟨3917734,4175184⟩,
  ⟨3917573,4175032⟩,
  ⟨3917411,4174879⟩,
  ⟨3917250,4174727⟩,
  ⟨3917089,4174575⟩,
  ⟨3916928,4174423⟩,
  ⟨3916767,4174271⟩,
  ⟨3916606,4174119⟩,
  ⟨3916445,4173967⟩,
  ⟨3916284,4173815⟩,
  ⟨3916123,4173663⟩,
  ⟨3915963,4173511⟩,
  ⟨3915802,4173359⟩,
  ⟨3915641,4173208⟩,
  ⟨3915481,4173056⟩,
  ⟨3915320,4172904⟩,
  ⟨3915159,4172753⟩,
  ⟨3914999,4172601⟩,
  ⟨3914838,4172450⟩
]

theorem screenA109300Block02976_03008 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02976 screenA109300Boundary03008 screenA109300Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 2976 screenA109300Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows03008_03040 : List CellEndpoint := [
  ⟨3914678,4172298⟩,
  ⟨3914518,4172147⟩,
  ⟨3914357,4171995⟩,
  ⟨3914197,4171844⟩,
  ⟨3914037,4171693⟩,
  ⟨3913877,4171541⟩,
  ⟨3913717,4171390⟩,
  ⟨3913557,4171239⟩,
  ⟨3913396,4171088⟩,
  ⟨3913237,4170937⟩,
  ⟨3913077,4170786⟩,
  ⟨3912917,4170635⟩,
  ⟨3912757,4170484⟩,
  ⟨3912597,4170333⟩,
  ⟨3912437,4170182⟩,
  ⟨3912278,4170031⟩,
  ⟨3912118,4169881⟩,
  ⟨3911958,4169730⟩,
  ⟨3911799,4169579⟩,
  ⟨3911639,4169429⟩,
  ⟨3911480,4169278⟩,
  ⟨3911320,4169128⟩,
  ⟨3911161,4168977⟩,
  ⟨3911002,4168827⟩,
  ⟨3910842,4168676⟩,
  ⟨3910683,4168526⟩,
  ⟨3910524,4168376⟩,
  ⟨3910365,4168225⟩,
  ⟨3910206,4168075⟩,
  ⟨3910047,4167925⟩,
  ⟨3909888,4167775⟩,
  ⟨3909729,4167625⟩
]

theorem screenA109300Block03008_03040 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03008 screenA109300Boundary03040 screenA109300Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 3008 screenA109300Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows03040_03072 : List CellEndpoint := [
  ⟨3909570,4167475⟩,
  ⟨3909411,4167325⟩,
  ⟨3909252,4167175⟩,
  ⟨3909093,4167025⟩,
  ⟨3908935,4166875⟩,
  ⟨3908776,4166725⟩,
  ⟨3908617,4166575⟩,
  ⟨3908459,4166426⟩,
  ⟨3908300,4166276⟩,
  ⟨3908142,4166126⟩,
  ⟨3907983,4165977⟩,
  ⟨3907825,4165827⟩,
  ⟨3907667,4165678⟩,
  ⟨3907508,4165528⟩,
  ⟨3907350,4165379⟩,
  ⟨3907192,4165229⟩,
  ⟨3907034,4165080⟩,
  ⟨3906876,4164931⟩,
  ⟨3906717,4164782⟩,
  ⟨3906559,4164632⟩,
  ⟨3906401,4164483⟩,
  ⟨3906243,4164334⟩,
  ⟨3906086,4164185⟩,
  ⟨3905928,4164036⟩,
  ⟨3905770,4163887⟩,
  ⟨3905612,4163738⟩,
  ⟨3905454,4163589⟩,
  ⟨3905297,4163440⟩,
  ⟨3905139,4163292⟩,
  ⟨3904982,4163143⟩,
  ⟨3904824,4162994⟩,
  ⟨3904667,4162845⟩
]

theorem screenA109300Block03040_03072 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03040 screenA109300Boundary03072 screenA109300Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 3040 screenA109300Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows02560_02624 : List CellEndpoint := screenA109300Rows02560_02592++screenA109300Rows02592_02624
theorem screenA109300Block02560_02624 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02560 screenA109300Boundary02624 screenA109300Rows02560_02624 :=
  screenA109300Block02560_02592.append screenA109300Block02592_02624

def screenA109300Rows02624_02688 : List CellEndpoint := screenA109300Rows02624_02656++screenA109300Rows02656_02688
theorem screenA109300Block02624_02688 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02624 screenA109300Boundary02688 screenA109300Rows02624_02688 :=
  screenA109300Block02624_02656.append screenA109300Block02656_02688

def screenA109300Rows02560_02688 : List CellEndpoint := screenA109300Rows02560_02624++screenA109300Rows02624_02688
theorem screenA109300Block02560_02688 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02560 screenA109300Boundary02688 screenA109300Rows02560_02688 :=
  screenA109300Block02560_02624.append screenA109300Block02624_02688

def screenA109300Rows02688_02752 : List CellEndpoint := screenA109300Rows02688_02720++screenA109300Rows02720_02752
theorem screenA109300Block02688_02752 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02688 screenA109300Boundary02752 screenA109300Rows02688_02752 :=
  screenA109300Block02688_02720.append screenA109300Block02720_02752

def screenA109300Rows02752_02816 : List CellEndpoint := screenA109300Rows02752_02784++screenA109300Rows02784_02816
theorem screenA109300Block02752_02816 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02752 screenA109300Boundary02816 screenA109300Rows02752_02816 :=
  screenA109300Block02752_02784.append screenA109300Block02784_02816

def screenA109300Rows02688_02816 : List CellEndpoint := screenA109300Rows02688_02752++screenA109300Rows02752_02816
theorem screenA109300Block02688_02816 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02688 screenA109300Boundary02816 screenA109300Rows02688_02816 :=
  screenA109300Block02688_02752.append screenA109300Block02752_02816

def screenA109300Rows02560_02816 : List CellEndpoint := screenA109300Rows02560_02688++screenA109300Rows02688_02816
theorem screenA109300Block02560_02816 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02560 screenA109300Boundary02816 screenA109300Rows02560_02816 :=
  screenA109300Block02560_02688.append screenA109300Block02688_02816

def screenA109300Rows02816_02880 : List CellEndpoint := screenA109300Rows02816_02848++screenA109300Rows02848_02880
theorem screenA109300Block02816_02880 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02816 screenA109300Boundary02880 screenA109300Rows02816_02880 :=
  screenA109300Block02816_02848.append screenA109300Block02848_02880

def screenA109300Rows02880_02944 : List CellEndpoint := screenA109300Rows02880_02912++screenA109300Rows02912_02944
theorem screenA109300Block02880_02944 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02880 screenA109300Boundary02944 screenA109300Rows02880_02944 :=
  screenA109300Block02880_02912.append screenA109300Block02912_02944

def screenA109300Rows02816_02944 : List CellEndpoint := screenA109300Rows02816_02880++screenA109300Rows02880_02944
theorem screenA109300Block02816_02944 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02816 screenA109300Boundary02944 screenA109300Rows02816_02944 :=
  screenA109300Block02816_02880.append screenA109300Block02880_02944

def screenA109300Rows02944_03008 : List CellEndpoint := screenA109300Rows02944_02976++screenA109300Rows02976_03008
theorem screenA109300Block02944_03008 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02944 screenA109300Boundary03008 screenA109300Rows02944_03008 :=
  screenA109300Block02944_02976.append screenA109300Block02976_03008

def screenA109300Rows03008_03072 : List CellEndpoint := screenA109300Rows03008_03040++screenA109300Rows03040_03072
theorem screenA109300Block03008_03072 : GridCertificateBlock screenA109300Parameters screenA109300Boundary03008 screenA109300Boundary03072 screenA109300Rows03008_03072 :=
  screenA109300Block03008_03040.append screenA109300Block03040_03072

def screenA109300Rows02944_03072 : List CellEndpoint := screenA109300Rows02944_03008++screenA109300Rows03008_03072
theorem screenA109300Block02944_03072 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02944 screenA109300Boundary03072 screenA109300Rows02944_03072 :=
  screenA109300Block02944_03008.append screenA109300Block03008_03072

def screenA109300Rows02816_03072 : List CellEndpoint := screenA109300Rows02816_02944++screenA109300Rows02944_03072
theorem screenA109300Block02816_03072 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02816 screenA109300Boundary03072 screenA109300Rows02816_03072 :=
  screenA109300Block02816_02944.append screenA109300Block02944_03072

def screenA109300Rows02560_03072 : List CellEndpoint := screenA109300Rows02560_02816++screenA109300Rows02816_03072
theorem screenA109300Block02560_03072 : GridCertificateBlock screenA109300Parameters screenA109300Boundary02560 screenA109300Boundary03072 screenA109300Rows02560_03072 :=
  screenA109300Block02560_02816.append screenA109300Block02816_03072

end V8.RealModel.ScreenGrid
