import V8Math.ScreenB531900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridScaledChecks

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB531900Rows09216_09248 : List CellEndpoint := [
  ⟨3776865,4043284⟩,
  ⟨3776810,4043233⟩,
  ⟨3776755,4043182⟩,
  ⟨3776700,4043132⟩,
  ⟨3776646,4043081⟩,
  ⟨3776591,4043030⟩,
  ⟨3776536,4042979⟩,
  ⟨3776482,4042928⟩,
  ⟨3776427,4042877⟩,
  ⟨3776372,4042827⟩,
  ⟨3776318,4042776⟩,
  ⟨3776263,4042725⟩,
  ⟨3776208,4042674⟩,
  ⟨3776154,4042623⟩,
  ⟨3776099,4042573⟩,
  ⟨3776044,4042522⟩,
  ⟨3775990,4042471⟩,
  ⟨3775935,4042420⟩,
  ⟨3775881,4042369⟩,
  ⟨3775826,4042319⟩,
  ⟨3775771,4042268⟩,
  ⟨3775717,4042217⟩,
  ⟨3775662,4042166⟩,
  ⟨3775608,4042116⟩,
  ⟨3775553,4042065⟩,
  ⟨3775498,4042014⟩,
  ⟨3775444,4041963⟩,
  ⟨3775389,4041913⟩,
  ⟨3775335,4041862⟩,
  ⟨3775280,4041811⟩,
  ⟨3775225,4041761⟩,
  ⟨3775171,4041710⟩
]

theorem screenB531900Block09216_09248 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09216 screenB531900Boundary09248 screenB531900Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 9216 screenB531900Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows09248_09280 : List CellEndpoint := [
  ⟨3775116,4041659⟩,
  ⟨3775062,4041608⟩,
  ⟨3775007,4041558⟩,
  ⟨3774953,4041507⟩,
  ⟨3774898,4041456⟩,
  ⟨3774844,4041406⟩,
  ⟨3774789,4041355⟩,
  ⟨3774735,4041304⟩,
  ⟨3774680,4041254⟩,
  ⟨3774626,4041203⟩,
  ⟨3774571,4041152⟩,
  ⟨3774517,4041102⟩,
  ⟨3774462,4041051⟩,
  ⟨3774408,4041000⟩,
  ⟨3774353,4040950⟩,
  ⟨3774299,4040899⟩,
  ⟨3774244,4040849⟩,
  ⟨3774190,4040798⟩,
  ⟨3774135,4040747⟩,
  ⟨3774081,4040697⟩,
  ⟨3774026,4040646⟩,
  ⟨3773972,4040595⟩,
  ⟨3773917,4040545⟩,
  ⟨3773863,4040494⟩,
  ⟨3773808,4040444⟩,
  ⟨3773754,4040393⟩,
  ⟨3773700,4040343⟩,
  ⟨3773645,4040292⟩,
  ⟨3773591,4040241⟩,
  ⟨3773536,4040191⟩,
  ⟨3773482,4040140⟩,
  ⟨3773428,4040090⟩
]

theorem screenB531900Block09248_09280 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09248 screenB531900Boundary09280 screenB531900Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 9248 screenB531900Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows09280_09312 : List CellEndpoint := [
  ⟨3773373,4040039⟩,
  ⟨3773319,4039989⟩,
  ⟨3773264,4039938⟩,
  ⟨3773210,4039888⟩,
  ⟨3773156,4039837⟩,
  ⟨3773101,4039786⟩,
  ⟨3773047,4039736⟩,
  ⟨3772992,4039685⟩,
  ⟨3772938,4039635⟩,
  ⟨3772884,4039584⟩,
  ⟨3772829,4039534⟩,
  ⟨3772775,4039483⟩,
  ⟨3772721,4039433⟩,
  ⟨3772666,4039382⟩,
  ⟨3772612,4039332⟩,
  ⟨3772558,4039282⟩,
  ⟨3772503,4039231⟩,
  ⟨3772449,4039181⟩,
  ⟨3772395,4039130⟩,
  ⟨3772340,4039080⟩,
  ⟨3772286,4039029⟩,
  ⟨3772232,4038979⟩,
  ⟨3772177,4038928⟩,
  ⟨3772123,4038878⟩,
  ⟨3772069,4038827⟩,
  ⟨3772015,4038777⟩,
  ⟨3771960,4038727⟩,
  ⟨3771906,4038676⟩,
  ⟨3771852,4038626⟩,
  ⟨3771797,4038575⟩,
  ⟨3771743,4038525⟩,
  ⟨3771689,4038475⟩
]

theorem screenB531900Block09280_09312 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09280 screenB531900Boundary09312 screenB531900Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 9280 screenB531900Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows09312_09344 : List CellEndpoint := [
  ⟨3771635,4038424⟩,
  ⟨3771580,4038374⟩,
  ⟨3771526,4038323⟩,
  ⟨3771472,4038273⟩,
  ⟨3771418,4038223⟩,
  ⟨3771364,4038172⟩,
  ⟨3771309,4038122⟩,
  ⟨3771255,4038072⟩,
  ⟨3771201,4038021⟩,
  ⟨3771147,4037971⟩,
  ⟨3771092,4037921⟩,
  ⟨3771038,4037870⟩,
  ⟨3770984,4037820⟩,
  ⟨3770930,4037770⟩,
  ⟨3770876,4037719⟩,
  ⟨3770822,4037669⟩,
  ⟨3770767,4037619⟩,
  ⟨3770713,4037568⟩,
  ⟨3770659,4037518⟩,
  ⟨3770605,4037468⟩,
  ⟨3770551,4037417⟩,
  ⟨3770497,4037367⟩,
  ⟨3770442,4037317⟩,
  ⟨3770388,4037266⟩,
  ⟨3770334,4037216⟩,
  ⟨3770280,4037166⟩,
  ⟨3770226,4037116⟩,
  ⟨3770172,4037065⟩,
  ⟨3770118,4037015⟩,
  ⟨3770064,4036965⟩,
  ⟨3770009,4036915⟩,
  ⟨3769955,4036864⟩
]

theorem screenB531900Block09312_09344 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09312 screenB531900Boundary09344 screenB531900Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 9312 screenB531900Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows09344_09376 : List CellEndpoint := [
  ⟨3769901,4036814⟩,
  ⟨3769847,4036764⟩,
  ⟨3769793,4036714⟩,
  ⟨3769739,4036663⟩,
  ⟨3769685,4036613⟩,
  ⟨3769631,4036563⟩,
  ⟨3769577,4036513⟩,
  ⟨3769523,4036463⟩,
  ⟨3769469,4036412⟩,
  ⟨3769415,4036362⟩,
  ⟨3769361,4036312⟩,
  ⟨3769307,4036262⟩,
  ⟨3769253,4036212⟩,
  ⟨3769199,4036162⟩,
  ⟨3769145,4036111⟩,
  ⟨3769091,4036061⟩,
  ⟨3769036,4036011⟩,
  ⟨3768982,4035961⟩,
  ⟨3768928,4035911⟩,
  ⟨3768874,4035861⟩,
  ⟨3768820,4035810⟩,
  ⟨3768767,4035760⟩,
  ⟨3768713,4035710⟩,
  ⟨3768659,4035660⟩,
  ⟨3768605,4035610⟩,
  ⟨3768551,4035560⟩,
  ⟨3768497,4035510⟩,
  ⟨3768443,4035460⟩,
  ⟨3768389,4035409⟩,
  ⟨3768335,4035359⟩,
  ⟨3768281,4035309⟩,
  ⟨3768227,4035259⟩
]

theorem screenB531900Block09344_09376 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09344 screenB531900Boundary09376 screenB531900Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 9344 screenB531900Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows09376_09408 : List CellEndpoint := [
  ⟨3768173,4035209⟩,
  ⟨3768119,4035159⟩,
  ⟨3768065,4035109⟩,
  ⟨3768011,4035059⟩,
  ⟨3767957,4035009⟩,
  ⟨3767903,4034959⟩,
  ⟨3767850,4034909⟩,
  ⟨3767796,4034859⟩,
  ⟨3767742,4034809⟩,
  ⟨3767688,4034759⟩,
  ⟨3767634,4034708⟩,
  ⟨3767580,4034658⟩,
  ⟨3767526,4034608⟩,
  ⟨3767472,4034558⟩,
  ⟨3767418,4034508⟩,
  ⟨3767364,4034458⟩,
  ⟨3767311,4034408⟩,
  ⟨3767257,4034358⟩,
  ⟨3767203,4034308⟩,
  ⟨3767149,4034258⟩,
  ⟨3767095,4034208⟩,
  ⟨3767041,4034158⟩,
  ⟨3766988,4034108⟩,
  ⟨3766934,4034058⟩,
  ⟨3766880,4034008⟩,
  ⟨3766826,4033958⟩,
  ⟨3766772,4033909⟩,
  ⟨3766718,4033859⟩,
  ⟨3766665,4033809⟩,
  ⟨3766611,4033759⟩,
  ⟨3766557,4033709⟩,
  ⟨3766503,4033659⟩
]

theorem screenB531900Block09376_09408 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09376 screenB531900Boundary09408 screenB531900Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 9376 screenB531900Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows09408_09440 : List CellEndpoint := [
  ⟨3766449,4033609⟩,
  ⟨3766396,4033559⟩,
  ⟨3766342,4033509⟩,
  ⟨3766288,4033459⟩,
  ⟨3766234,4033409⟩,
  ⟨3766180,4033359⟩,
  ⟨3766127,4033309⟩,
  ⟨3766073,4033259⟩,
  ⟨3766019,4033210⟩,
  ⟨3765965,4033160⟩,
  ⟨3765912,4033110⟩,
  ⟨3765858,4033060⟩,
  ⟨3765804,4033010⟩,
  ⟨3765750,4032960⟩,
  ⟨3765697,4032910⟩,
  ⟨3765643,4032860⟩,
  ⟨3765589,4032811⟩,
  ⟨3765536,4032761⟩,
  ⟨3765482,4032711⟩,
  ⟨3765428,4032661⟩,
  ⟨3765374,4032611⟩,
  ⟨3765321,4032561⟩,
  ⟨3765267,4032512⟩,
  ⟨3765213,4032462⟩,
  ⟨3765160,4032412⟩,
  ⟨3765106,4032362⟩,
  ⟨3765052,4032312⟩,
  ⟨3764999,4032262⟩,
  ⟨3764945,4032213⟩,
  ⟨3764891,4032163⟩,
  ⟨3764838,4032113⟩,
  ⟨3764784,4032063⟩
]

theorem screenB531900Block09408_09440 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09408 screenB531900Boundary09440 screenB531900Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 9408 screenB531900Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows09440_09472 : List CellEndpoint := [
  ⟨3764730,4032014⟩,
  ⟨3764677,4031964⟩,
  ⟨3764623,4031914⟩,
  ⟨3764570,4031864⟩,
  ⟨3764516,4031814⟩,
  ⟨3764462,4031765⟩,
  ⟨3764409,4031715⟩,
  ⟨3764355,4031665⟩,
  ⟨3764301,4031615⟩,
  ⟨3764248,4031566⟩,
  ⟨3764194,4031516⟩,
  ⟨3764141,4031466⟩,
  ⟨3764087,4031417⟩,
  ⟨3764033,4031367⟩,
  ⟨3763980,4031317⟩,
  ⟨3763926,4031267⟩,
  ⟨3763873,4031218⟩,
  ⟨3763819,4031168⟩,
  ⟨3763766,4031118⟩,
  ⟨3763712,4031069⟩,
  ⟨3763659,4031019⟩,
  ⟨3763605,4030969⟩,
  ⟨3763551,4030920⟩,
  ⟨3763498,4030870⟩,
  ⟨3763444,4030820⟩,
  ⟨3763391,4030771⟩,
  ⟨3763337,4030721⟩,
  ⟨3763284,4030671⟩,
  ⟨3763230,4030622⟩,
  ⟨3763177,4030572⟩,
  ⟨3763123,4030522⟩,
  ⟨3763070,4030473⟩
]

theorem screenB531900Block09440_09472 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09440 screenB531900Boundary09472 screenB531900Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 9440 screenB531900Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows09472_09504 : List CellEndpoint := [
  ⟨3763016,4030423⟩,
  ⟨3762963,4030373⟩,
  ⟨3762909,4030324⟩,
  ⟨3762856,4030274⟩,
  ⟨3762803,4030225⟩,
  ⟨3762749,4030175⟩,
  ⟨3762696,4030125⟩,
  ⟨3762642,4030076⟩,
  ⟨3762589,4030026⟩,
  ⟨3762535,4029977⟩,
  ⟨3762482,4029927⟩,
  ⟨3762428,4029877⟩,
  ⟨3762375,4029828⟩,
  ⟨3762322,4029778⟩,
  ⟨3762268,4029729⟩,
  ⟨3762215,4029679⟩,
  ⟨3762161,4029630⟩,
  ⟨3762108,4029580⟩,
  ⟨3762055,4029530⟩,
  ⟨3762001,4029481⟩,
  ⟨3761948,4029431⟩,
  ⟨3761894,4029382⟩,
  ⟨3761841,4029332⟩,
  ⟨3761788,4029283⟩,
  ⟨3761734,4029233⟩,
  ⟨3761681,4029184⟩,
  ⟨3761628,4029134⟩,
  ⟨3761574,4029085⟩,
  ⟨3761521,4029035⟩,
  ⟨3761467,4028986⟩,
  ⟨3761414,4028936⟩,
  ⟨3761361,4028887⟩
]

theorem screenB531900Block09472_09504 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09472 screenB531900Boundary09504 screenB531900Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 9472 screenB531900Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows09504_09536 : List CellEndpoint := [
  ⟨3761307,4028837⟩,
  ⟨3761254,4028788⟩,
  ⟨3761201,4028738⟩,
  ⟨3761147,4028689⟩,
  ⟨3761094,4028639⟩,
  ⟨3761041,4028590⟩,
  ⟨3760987,4028541⟩,
  ⟨3760934,4028491⟩,
  ⟨3760881,4028442⟩,
  ⟨3760828,4028392⟩,
  ⟨3760774,4028343⟩,
  ⟨3760721,4028293⟩,
  ⟨3760668,4028244⟩,
  ⟨3760614,4028194⟩,
  ⟨3760561,4028145⟩,
  ⟨3760508,4028096⟩,
  ⟨3760455,4028046⟩,
  ⟨3760401,4027997⟩,
  ⟨3760348,4027947⟩,
  ⟨3760295,4027898⟩,
  ⟨3760242,4027849⟩,
  ⟨3760188,4027799⟩,
  ⟨3760135,4027750⟩,
  ⟨3760082,4027701⟩,
  ⟨3760029,4027651⟩,
  ⟨3759975,4027602⟩,
  ⟨3759922,4027552⟩,
  ⟨3759869,4027503⟩,
  ⟨3759816,4027454⟩,
  ⟨3759762,4027404⟩,
  ⟨3759709,4027355⟩,
  ⟨3759656,4027306⟩
]

theorem screenB531900Block09504_09536 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09504 screenB531900Boundary09536 screenB531900Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 9504 screenB531900Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows09536_09568 : List CellEndpoint := [
  ⟨3759603,4027256⟩,
  ⟨3759550,4027207⟩,
  ⟨3759496,4027158⟩,
  ⟨3759443,4027108⟩,
  ⟨3759390,4027059⟩,
  ⟨3759337,4027010⟩,
  ⟨3759284,4026960⟩,
  ⟨3759230,4026911⟩,
  ⟨3759177,4026862⟩,
  ⟨3759124,4026813⟩,
  ⟨3759071,4026763⟩,
  ⟨3759018,4026714⟩,
  ⟨3758965,4026665⟩,
  ⟨3758912,4026615⟩,
  ⟨3758858,4026566⟩,
  ⟨3758805,4026517⟩,
  ⟨3758752,4026468⟩,
  ⟨3758699,4026418⟩,
  ⟨3758646,4026369⟩,
  ⟨3758593,4026320⟩,
  ⟨3758540,4026271⟩,
  ⟨3758487,4026221⟩,
  ⟨3758434,4026172⟩,
  ⟨3758380,4026123⟩,
  ⟨3758327,4026074⟩,
  ⟨3758274,4026025⟩,
  ⟨3758221,4025975⟩,
  ⟨3758168,4025926⟩,
  ⟨3758115,4025877⟩,
  ⟨3758062,4025828⟩,
  ⟨3758009,4025779⟩,
  ⟨3757956,4025729⟩
]

theorem screenB531900Block09536_09568 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09536 screenB531900Boundary09568 screenB531900Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 9536 screenB531900Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows09568_09600 : List CellEndpoint := [
  ⟨3757903,4025680⟩,
  ⟨3757850,4025631⟩,
  ⟨3757797,4025582⟩,
  ⟨3757744,4025533⟩,
  ⟨3757691,4025483⟩,
  ⟨3757638,4025434⟩,
  ⟨3757585,4025385⟩,
  ⟨3757532,4025336⟩,
  ⟨3757479,4025287⟩,
  ⟨3757426,4025238⟩,
  ⟨3757373,4025189⟩,
  ⟨3757320,4025139⟩,
  ⟨3757267,4025090⟩,
  ⟨3757214,4025041⟩,
  ⟨3757161,4024992⟩,
  ⟨3757108,4024943⟩,
  ⟨3757055,4024894⟩,
  ⟨3757002,4024845⟩,
  ⟨3756949,4024796⟩,
  ⟨3756896,4024747⟩,
  ⟨3756843,4024697⟩,
  ⟨3756790,4024648⟩,
  ⟨3756737,4024599⟩,
  ⟨3756684,4024550⟩,
  ⟨3756631,4024501⟩,
  ⟨3756578,4024452⟩,
  ⟨3756525,4024403⟩,
  ⟨3756472,4024354⟩,
  ⟨3756419,4024305⟩,
  ⟨3756367,4024256⟩,
  ⟨3756314,4024207⟩,
  ⟨3756261,4024158⟩
]

theorem screenB531900Block09568_09600 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09568 screenB531900Boundary09600 screenB531900Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 9568 screenB531900Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows09600_09632 : List CellEndpoint := [
  ⟨3756208,4024109⟩,
  ⟨3756155,4024060⟩,
  ⟨3756102,4024011⟩,
  ⟨3756049,4023962⟩,
  ⟨3755996,4023913⟩,
  ⟨3755943,4023864⟩,
  ⟨3755891,4023815⟩,
  ⟨3755838,4023766⟩,
  ⟨3755785,4023717⟩,
  ⟨3755732,4023668⟩,
  ⟨3755679,4023619⟩,
  ⟨3755626,4023570⟩,
  ⟨3755573,4023521⟩,
  ⟨3755521,4023472⟩,
  ⟨3755468,4023423⟩,
  ⟨3755415,4023374⟩,
  ⟨3755362,4023325⟩,
  ⟨3755309,4023276⟩,
  ⟨3755256,4023227⟩,
  ⟨3755204,4023178⟩,
  ⟨3755151,4023129⟩,
  ⟨3755098,4023080⟩,
  ⟨3755045,4023031⟩,
  ⟨3754992,4022982⟩,
  ⟨3754940,4022933⟩,
  ⟨3754887,4022884⟩,
  ⟨3754834,4022835⟩,
  ⟨3754781,4022786⟩,
  ⟨3754729,4022737⟩,
  ⟨3754676,4022689⟩,
  ⟨3754623,4022640⟩,
  ⟨3754570,4022591⟩
]

theorem screenB531900Block09600_09632 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09600 screenB531900Boundary09632 screenB531900Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 9600 screenB531900Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows09632_09664 : List CellEndpoint := [
  ⟨3754517,4022542⟩,
  ⟨3754465,4022493⟩,
  ⟨3754412,4022444⟩,
  ⟨3754359,4022395⟩,
  ⟨3754306,4022346⟩,
  ⟨3754254,4022297⟩,
  ⟨3754201,4022249⟩,
  ⟨3754148,4022200⟩,
  ⟨3754095,4022151⟩,
  ⟨3754043,4022102⟩,
  ⟨3753990,4022053⟩,
  ⟨3753937,4022004⟩,
  ⟨3753885,4021956⟩,
  ⟨3753832,4021907⟩,
  ⟨3753779,4021858⟩,
  ⟨3753726,4021809⟩,
  ⟨3753674,4021760⟩,
  ⟨3753621,4021711⟩,
  ⟨3753568,4021663⟩,
  ⟨3753516,4021614⟩,
  ⟨3753463,4021565⟩,
  ⟨3753410,4021516⟩,
  ⟨3753358,4021467⟩,
  ⟨3753305,4021419⟩,
  ⟨3753252,4021370⟩,
  ⟨3753200,4021321⟩,
  ⟨3753147,4021272⟩,
  ⟨3753094,4021224⟩,
  ⟨3753042,4021175⟩,
  ⟨3752989,4021126⟩,
  ⟨3752937,4021077⟩,
  ⟨3752884,4021028⟩
]

theorem screenB531900Block09632_09664 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09632 screenB531900Boundary09664 screenB531900Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 9632 screenB531900Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows09664_09696 : List CellEndpoint := [
  ⟨3752831,4020980⟩,
  ⟨3752779,4020931⟩,
  ⟨3752726,4020882⟩,
  ⟨3752674,4020834⟩,
  ⟨3752621,4020785⟩,
  ⟨3752568,4020736⟩,
  ⟨3752516,4020687⟩,
  ⟨3752463,4020639⟩,
  ⟨3752411,4020590⟩,
  ⟨3752358,4020541⟩,
  ⟨3752305,4020492⟩,
  ⟨3752253,4020444⟩,
  ⟨3752200,4020395⟩,
  ⟨3752148,4020346⟩,
  ⟨3752095,4020298⟩,
  ⟨3752043,4020249⟩,
  ⟨3751990,4020200⟩,
  ⟨3751937,4020152⟩,
  ⟨3751885,4020103⟩,
  ⟨3751832,4020054⟩,
  ⟨3751780,4020006⟩,
  ⟨3751727,4019957⟩,
  ⟨3751675,4019908⟩,
  ⟨3751622,4019860⟩,
  ⟨3751570,4019811⟩,
  ⟨3751517,4019762⟩,
  ⟨3751465,4019714⟩,
  ⟨3751412,4019665⟩,
  ⟨3751360,4019617⟩,
  ⟨3751307,4019568⟩,
  ⟨3751255,4019519⟩,
  ⟨3751202,4019471⟩
]

theorem screenB531900Block09664_09696 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09664 screenB531900Boundary09696 screenB531900Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 9664 screenB531900Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows09696_09728 : List CellEndpoint := [
  ⟨3751150,4019422⟩,
  ⟨3751097,4019374⟩,
  ⟨3751045,4019325⟩,
  ⟨3750993,4019276⟩,
  ⟨3750940,4019228⟩,
  ⟨3750888,4019179⟩,
  ⟨3750835,4019131⟩,
  ⟨3750783,4019082⟩,
  ⟨3750730,4019034⟩,
  ⟨3750678,4018985⟩,
  ⟨3750625,4018936⟩,
  ⟨3750573,4018888⟩,
  ⟨3750521,4018839⟩,
  ⟨3750468,4018791⟩,
  ⟨3750416,4018742⟩,
  ⟨3750363,4018694⟩,
  ⟨3750311,4018645⟩,
  ⟨3750259,4018597⟩,
  ⟨3750206,4018548⟩,
  ⟨3750154,4018500⟩,
  ⟨3750101,4018451⟩,
  ⟨3750049,4018403⟩,
  ⟨3749997,4018354⟩,
  ⟨3749944,4018306⟩,
  ⟨3749892,4018257⟩,
  ⟨3749840,4018209⟩,
  ⟨3749787,4018160⟩,
  ⟨3749735,4018112⟩,
  ⟨3749683,4018063⟩,
  ⟨3749630,4018015⟩,
  ⟨3749578,4017966⟩,
  ⟨3749526,4017918⟩
]

theorem screenB531900Block09696_09728 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09696 screenB531900Boundary09728 screenB531900Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 9696 screenB531900Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows09728_09760 : List CellEndpoint := [
  ⟨3749473,4017869⟩,
  ⟨3749421,4017821⟩,
  ⟨3749369,4017772⟩,
  ⟨3749316,4017724⟩,
  ⟨3749264,4017675⟩,
  ⟨3749212,4017627⟩,
  ⟨3749159,4017579⟩,
  ⟨3749107,4017530⟩,
  ⟨3749055,4017482⟩,
  ⟨3749003,4017433⟩,
  ⟨3748950,4017385⟩,
  ⟨3748898,4017336⟩,
  ⟨3748846,4017288⟩,
  ⟨3748793,4017240⟩,
  ⟨3748741,4017191⟩,
  ⟨3748689,4017143⟩,
  ⟨3748637,4017094⟩,
  ⟨3748584,4017046⟩,
  ⟨3748532,4016998⟩,
  ⟨3748480,4016949⟩,
  ⟨3748428,4016901⟩,
  ⟨3748375,4016853⟩,
  ⟨3748323,4016804⟩,
  ⟨3748271,4016756⟩,
  ⟨3748219,4016707⟩,
  ⟨3748166,4016659⟩,
  ⟨3748114,4016611⟩,
  ⟨3748062,4016562⟩,
  ⟨3748010,4016514⟩,
  ⟨3747958,4016466⟩,
  ⟨3747905,4016417⟩,
  ⟨3747853,4016369⟩
]

theorem screenB531900Block09728_09760 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09728 screenB531900Boundary09760 screenB531900Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 9728 screenB531900Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows09760_09792 : List CellEndpoint := [
  ⟨3747801,4016321⟩,
  ⟨3747749,4016273⟩,
  ⟨3747697,4016224⟩,
  ⟨3747644,4016176⟩,
  ⟨3747592,4016128⟩,
  ⟨3747540,4016079⟩,
  ⟨3747488,4016031⟩,
  ⟨3747436,4015983⟩,
  ⟨3747384,4015934⟩,
  ⟨3747331,4015886⟩,
  ⟨3747279,4015838⟩,
  ⟨3747227,4015790⟩,
  ⟨3747175,4015741⟩,
  ⟨3747123,4015693⟩,
  ⟨3747071,4015645⟩,
  ⟨3747019,4015597⟩,
  ⟨3746966,4015548⟩,
  ⟨3746914,4015500⟩,
  ⟨3746862,4015452⟩,
  ⟨3746810,4015404⟩,
  ⟨3746758,4015355⟩,
  ⟨3746706,4015307⟩,
  ⟨3746654,4015259⟩,
  ⟨3746602,4015211⟩,
  ⟨3746550,4015163⟩,
  ⟨3746498,4015114⟩,
  ⟨3746445,4015066⟩,
  ⟨3746393,4015018⟩,
  ⟨3746341,4014970⟩,
  ⟨3746289,4014922⟩,
  ⟨3746237,4014873⟩,
  ⟨3746185,4014825⟩
]

theorem screenB531900Block09760_09792 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09760 screenB531900Boundary09792 screenB531900Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 9760 screenB531900Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows09792_09824 : List CellEndpoint := [
  ⟨3746133,4014777⟩,
  ⟨3746081,4014729⟩,
  ⟨3746029,4014681⟩,
  ⟨3745977,4014632⟩,
  ⟨3745925,4014584⟩,
  ⟨3745873,4014536⟩,
  ⟨3745821,4014488⟩,
  ⟨3745769,4014440⟩,
  ⟨3745717,4014392⟩,
  ⟨3745665,4014344⟩,
  ⟨3745613,4014295⟩,
  ⟨3745561,4014247⟩,
  ⟨3745509,4014199⟩,
  ⟨3745457,4014151⟩,
  ⟨3745405,4014103⟩,
  ⟨3745353,4014055⟩,
  ⟨3745301,4014007⟩,
  ⟨3745249,4013959⟩,
  ⟨3745197,4013911⟩,
  ⟨3745145,4013862⟩,
  ⟨3745093,4013814⟩,
  ⟨3745041,4013766⟩,
  ⟨3744989,4013718⟩,
  ⟨3744937,4013670⟩,
  ⟨3744885,4013622⟩,
  ⟨3744833,4013574⟩,
  ⟨3744781,4013526⟩,
  ⟨3744729,4013478⟩,
  ⟨3744677,4013430⟩,
  ⟨3744625,4013382⟩,
  ⟨3744574,4013334⟩,
  ⟨3744522,4013286⟩
]

theorem screenB531900Block09792_09824 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09792 screenB531900Boundary09824 screenB531900Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 9792 screenB531900Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows09824_09856 : List CellEndpoint := [
  ⟨3744470,4013238⟩,
  ⟨3744418,4013190⟩,
  ⟨3744366,4013142⟩,
  ⟨3744314,4013094⟩,
  ⟨3744262,4013045⟩,
  ⟨3744210,4012997⟩,
  ⟨3744158,4012949⟩,
  ⟨3744107,4012901⟩,
  ⟨3744055,4012853⟩,
  ⟨3744003,4012805⟩,
  ⟨3743951,4012757⟩,
  ⟨3743899,4012709⟩,
  ⟨3743847,4012661⟩,
  ⟨3743795,4012614⟩,
  ⟨3743743,4012566⟩,
  ⟨3743692,4012518⟩,
  ⟨3743640,4012470⟩,
  ⟨3743588,4012422⟩,
  ⟨3743536,4012374⟩,
  ⟨3743484,4012326⟩,
  ⟨3743432,4012278⟩,
  ⟨3743381,4012230⟩,
  ⟨3743329,4012182⟩,
  ⟨3743277,4012134⟩,
  ⟨3743225,4012086⟩,
  ⟨3743173,4012038⟩,
  ⟨3743122,4011990⟩,
  ⟨3743070,4011942⟩,
  ⟨3743018,4011894⟩,
  ⟨3742966,4011846⟩,
  ⟨3742914,4011799⟩,
  ⟨3742863,4011751⟩
]

theorem screenB531900Block09824_09856 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09824 screenB531900Boundary09856 screenB531900Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 9824 screenB531900Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows09856_09888 : List CellEndpoint := [
  ⟨3742811,4011703⟩,
  ⟨3742759,4011655⟩,
  ⟨3742707,4011607⟩,
  ⟨3742656,4011559⟩,
  ⟨3742604,4011511⟩,
  ⟨3742552,4011463⟩,
  ⟨3742500,4011415⟩,
  ⟨3742449,4011368⟩,
  ⟨3742397,4011320⟩,
  ⟨3742345,4011272⟩,
  ⟨3742293,4011224⟩,
  ⟨3742242,4011176⟩,
  ⟨3742190,4011128⟩,
  ⟨3742138,4011080⟩,
  ⟨3742086,4011033⟩,
  ⟨3742035,4010985⟩,
  ⟨3741983,4010937⟩,
  ⟨3741931,4010889⟩,
  ⟨3741880,4010841⟩,
  ⟨3741828,4010793⟩,
  ⟨3741776,4010746⟩,
  ⟨3741725,4010698⟩,
  ⟨3741673,4010650⟩,
  ⟨3741621,4010602⟩,
  ⟨3741570,4010554⟩,
  ⟨3741518,4010507⟩,
  ⟨3741466,4010459⟩,
  ⟨3741415,4010411⟩,
  ⟨3741363,4010363⟩,
  ⟨3741311,4010316⟩,
  ⟨3741260,4010268⟩,
  ⟨3741208,4010220⟩
]

theorem screenB531900Block09856_09888 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09856 screenB531900Boundary09888 screenB531900Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 9856 screenB531900Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows09888_09920 : List CellEndpoint := [
  ⟨3741156,4010172⟩,
  ⟨3741105,4010125⟩,
  ⟨3741053,4010077⟩,
  ⟨3741001,4010029⟩,
  ⟨3740950,4009981⟩,
  ⟨3740898,4009934⟩,
  ⟨3740847,4009886⟩,
  ⟨3740795,4009838⟩,
  ⟨3740743,4009790⟩,
  ⟨3740692,4009743⟩,
  ⟨3740640,4009695⟩,
  ⟨3740589,4009647⟩,
  ⟨3740537,4009600⟩,
  ⟨3740485,4009552⟩,
  ⟨3740434,4009504⟩,
  ⟨3740382,4009456⟩,
  ⟨3740331,4009409⟩,
  ⟨3740279,4009361⟩,
  ⟨3740228,4009313⟩,
  ⟨3740176,4009266⟩,
  ⟨3740124,4009218⟩,
  ⟨3740073,4009170⟩,
  ⟨3740021,4009123⟩,
  ⟨3739970,4009075⟩,
  ⟨3739918,4009027⟩,
  ⟨3739867,4008980⟩,
  ⟨3739815,4008932⟩,
  ⟨3739764,4008884⟩,
  ⟨3739712,4008837⟩,
  ⟨3739661,4008789⟩,
  ⟨3739609,4008742⟩,
  ⟨3739558,4008694⟩
]

theorem screenB531900Block09888_09920 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09888 screenB531900Boundary09920 screenB531900Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 9888 screenB531900Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows09920_09952 : List CellEndpoint := [
  ⟨3739506,4008646⟩,
  ⟨3739455,4008599⟩,
  ⟨3739403,4008551⟩,
  ⟨3739352,4008503⟩,
  ⟨3739300,4008456⟩,
  ⟨3739249,4008408⟩,
  ⟨3739197,4008361⟩,
  ⟨3739146,4008313⟩,
  ⟨3739094,4008265⟩,
  ⟨3739043,4008218⟩,
  ⟨3738991,4008170⟩,
  ⟨3738940,4008123⟩,
  ⟨3738889,4008075⟩,
  ⟨3738837,4008028⟩,
  ⟨3738786,4007980⟩,
  ⟨3738734,4007932⟩,
  ⟨3738683,4007885⟩,
  ⟨3738631,4007837⟩,
  ⟨3738580,4007790⟩,
  ⟨3738528,4007742⟩,
  ⟨3738477,4007695⟩,
  ⟨3738426,4007647⟩,
  ⟨3738374,4007600⟩,
  ⟨3738323,4007552⟩,
  ⟨3738271,4007505⟩,
  ⟨3738220,4007457⟩,
  ⟨3738169,4007410⟩,
  ⟨3738117,4007362⟩,
  ⟨3738066,4007315⟩,
  ⟨3738014,4007267⟩,
  ⟨3737963,4007220⟩,
  ⟨3737912,4007172⟩
]

theorem screenB531900Block09920_09952 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09920 screenB531900Boundary09952 screenB531900Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 9920 screenB531900Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows09952_09984 : List CellEndpoint := [
  ⟨3737860,4007125⟩,
  ⟨3737809,4007077⟩,
  ⟨3737758,4007030⟩,
  ⟨3737706,4006982⟩,
  ⟨3737655,4006935⟩,
  ⟨3737604,4006887⟩,
  ⟨3737552,4006840⟩,
  ⟨3737501,4006792⟩,
  ⟨3737450,4006745⟩,
  ⟨3737398,4006697⟩,
  ⟨3737347,4006650⟩,
  ⟨3737296,4006603⟩,
  ⟨3737244,4006555⟩,
  ⟨3737193,4006508⟩,
  ⟨3737142,4006460⟩,
  ⟨3737090,4006413⟩,
  ⟨3737039,4006365⟩,
  ⟨3736988,4006318⟩,
  ⟨3736936,4006271⟩,
  ⟨3736885,4006223⟩,
  ⟨3736834,4006176⟩,
  ⟨3736783,4006128⟩,
  ⟨3736731,4006081⟩,
  ⟨3736680,4006034⟩,
  ⟨3736629,4005986⟩,
  ⟨3736577,4005939⟩,
  ⟨3736526,4005892⟩,
  ⟨3736475,4005844⟩,
  ⟨3736424,4005797⟩,
  ⟨3736372,4005749⟩,
  ⟨3736321,4005702⟩,
  ⟨3736270,4005655⟩
]

theorem screenB531900Block09952_09984 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09952 screenB531900Boundary09984 screenB531900Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 9952 screenB531900Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows09984_10016 : List CellEndpoint := [
  ⟨3736219,4005607⟩,
  ⟨3736168,4005560⟩,
  ⟨3736116,4005513⟩,
  ⟨3736065,4005465⟩,
  ⟨3736014,4005418⟩,
  ⟨3735963,4005371⟩,
  ⟨3735911,4005323⟩,
  ⟨3735860,4005276⟩,
  ⟨3735809,4005229⟩,
  ⟨3735758,4005181⟩,
  ⟨3735707,4005134⟩,
  ⟨3735655,4005087⟩,
  ⟨3735604,4005040⟩,
  ⟨3735553,4004992⟩,
  ⟨3735502,4004945⟩,
  ⟨3735451,4004898⟩,
  ⟨3735400,4004850⟩,
  ⟨3735348,4004803⟩,
  ⟨3735297,4004756⟩,
  ⟨3735246,4004709⟩,
  ⟨3735195,4004661⟩,
  ⟨3735144,4004614⟩,
  ⟨3735093,4004567⟩,
  ⟨3735041,4004520⟩,
  ⟨3734990,4004472⟩,
  ⟨3734939,4004425⟩,
  ⟨3734888,4004378⟩,
  ⟨3734837,4004331⟩,
  ⟨3734786,4004283⟩,
  ⟨3734735,4004236⟩,
  ⟨3734684,4004189⟩,
  ⟨3734633,4004142⟩
]

theorem screenB531900Block09984_10016 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09984 screenB531900Boundary10016 screenB531900Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 9984 screenB531900Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows10016_10048 : List CellEndpoint := [
  ⟨3734581,4004094⟩,
  ⟨3734530,4004047⟩,
  ⟨3734479,4004000⟩,
  ⟨3734428,4003953⟩,
  ⟨3734377,4003906⟩,
  ⟨3734326,4003858⟩,
  ⟨3734275,4003811⟩,
  ⟨3734224,4003764⟩,
  ⟨3734173,4003717⟩,
  ⟨3734122,4003670⟩,
  ⟨3734071,4003623⟩,
  ⟨3734020,4003575⟩,
  ⟨3733969,4003528⟩,
  ⟨3733918,4003481⟩,
  ⟨3733866,4003434⟩,
  ⟨3733815,4003387⟩,
  ⟨3733764,4003340⟩,
  ⟨3733713,4003292⟩,
  ⟨3733662,4003245⟩,
  ⟨3733611,4003198⟩,
  ⟨3733560,4003151⟩,
  ⟨3733509,4003104⟩,
  ⟨3733458,4003057⟩,
  ⟨3733407,4003010⟩,
  ⟨3733356,4002963⟩,
  ⟨3733305,4002915⟩,
  ⟨3733254,4002868⟩,
  ⟨3733203,4002821⟩,
  ⟨3733152,4002774⟩,
  ⟨3733101,4002727⟩,
  ⟨3733050,4002680⟩,
  ⟨3732999,4002633⟩
]

theorem screenB531900Block10016_10048 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10016 screenB531900Boundary10048 screenB531900Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 10016 screenB531900Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows10048_10080 : List CellEndpoint := [
  ⟨3732949,4002586⟩,
  ⟨3732898,4002539⟩,
  ⟨3732847,4002492⟩,
  ⟨3732796,4002445⟩,
  ⟨3732745,4002398⟩,
  ⟨3732694,4002351⟩,
  ⟨3732643,4002303⟩,
  ⟨3732592,4002256⟩,
  ⟨3732541,4002209⟩,
  ⟨3732490,4002162⟩,
  ⟨3732439,4002115⟩,
  ⟨3732388,4002068⟩,
  ⟨3732337,4002021⟩,
  ⟨3732286,4001974⟩,
  ⟨3732236,4001927⟩,
  ⟨3732185,4001880⟩,
  ⟨3732134,4001833⟩,
  ⟨3732083,4001786⟩,
  ⟨3732032,4001739⟩,
  ⟨3731981,4001692⟩,
  ⟨3731930,4001645⟩,
  ⟨3731879,4001598⟩,
  ⟨3731828,4001551⟩,
  ⟨3731778,4001504⟩,
  ⟨3731727,4001457⟩,
  ⟨3731676,4001410⟩,
  ⟨3731625,4001363⟩,
  ⟨3731574,4001316⟩,
  ⟨3731523,4001269⟩,
  ⟨3731472,4001222⟩,
  ⟨3731422,4001175⟩,
  ⟨3731371,4001128⟩
]

theorem screenB531900Block10048_10080 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10048 screenB531900Boundary10080 screenB531900Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 10048 screenB531900Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows10080_10112 : List CellEndpoint := [
  ⟨3731320,4001082⟩,
  ⟨3731269,4001035⟩,
  ⟨3731218,4000988⟩,
  ⟨3731167,4000941⟩,
  ⟨3731117,4000894⟩,
  ⟨3731066,4000847⟩,
  ⟨3731015,4000800⟩,
  ⟨3730964,4000753⟩,
  ⟨3730913,4000706⟩,
  ⟨3730862,4000659⟩,
  ⟨3730812,4000612⟩,
  ⟨3730761,4000565⟩,
  ⟨3730710,4000518⟩,
  ⟨3730659,4000472⟩,
  ⟨3730609,4000425⟩,
  ⟨3730558,4000378⟩,
  ⟨3730507,4000331⟩,
  ⟨3730456,4000284⟩,
  ⟨3730405,4000237⟩,
  ⟨3730355,4000190⟩,
  ⟨3730304,4000143⟩,
  ⟨3730253,4000097⟩,
  ⟨3730202,4000050⟩,
  ⟨3730152,4000003⟩,
  ⟨3730101,3999956⟩,
  ⟨3730050,3999909⟩,
  ⟨3729999,3999862⟩,
  ⟨3729949,3999816⟩,
  ⟨3729898,3999769⟩,
  ⟨3729847,3999722⟩,
  ⟨3729797,3999675⟩,
  ⟨3729746,3999628⟩
]

theorem screenB531900Block10080_10112 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10080 screenB531900Boundary10112 screenB531900Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 10080 screenB531900Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows10112_10144 : List CellEndpoint := [
  ⟨3729695,3999581⟩,
  ⟨3729644,3999535⟩,
  ⟨3729594,3999488⟩,
  ⟨3729543,3999441⟩,
  ⟨3729492,3999394⟩,
  ⟨3729442,3999347⟩,
  ⟨3729391,3999301⟩,
  ⟨3729340,3999254⟩,
  ⟨3729290,3999207⟩,
  ⟨3729239,3999160⟩,
  ⟨3729188,3999114⟩,
  ⟨3729138,3999067⟩,
  ⟨3729087,3999020⟩,
  ⟨3729036,3998973⟩,
  ⟨3728986,3998927⟩,
  ⟨3728935,3998880⟩,
  ⟨3728884,3998833⟩,
  ⟨3728834,3998786⟩,
  ⟨3728783,3998740⟩,
  ⟨3728733,3998693⟩,
  ⟨3728682,3998646⟩,
  ⟨3728631,3998599⟩,
  ⟨3728581,3998553⟩,
  ⟨3728530,3998506⟩,
  ⟨3728479,3998459⟩,
  ⟨3728429,3998412⟩,
  ⟨3728378,3998366⟩,
  ⟨3728328,3998319⟩,
  ⟨3728277,3998272⟩,
  ⟨3728226,3998226⟩,
  ⟨3728176,3998179⟩,
  ⟨3728125,3998132⟩
]

theorem screenB531900Block10112_10144 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10112 screenB531900Boundary10144 screenB531900Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 10112 screenB531900Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows10144_10176 : List CellEndpoint := [
  ⟨3728075,3998086⟩,
  ⟨3728024,3998039⟩,
  ⟨3727974,3997992⟩,
  ⟨3727923,3997946⟩,
  ⟨3727872,3997899⟩,
  ⟨3727822,3997852⟩,
  ⟨3727771,3997806⟩,
  ⟨3727721,3997759⟩,
  ⟨3727670,3997712⟩,
  ⟨3727620,3997666⟩,
  ⟨3727569,3997619⟩,
  ⟨3727519,3997572⟩,
  ⟨3727468,3997526⟩,
  ⟨3727418,3997479⟩,
  ⟨3727367,3997433⟩,
  ⟨3727317,3997386⟩,
  ⟨3727266,3997339⟩,
  ⟨3727216,3997293⟩,
  ⟨3727165,3997246⟩,
  ⟨3727115,3997199⟩,
  ⟨3727064,3997153⟩,
  ⟨3727014,3997106⟩,
  ⟨3726963,3997060⟩,
  ⟨3726913,3997013⟩,
  ⟨3726862,3996967⟩,
  ⟨3726812,3996920⟩,
  ⟨3726761,3996873⟩,
  ⟨3726711,3996827⟩,
  ⟨3726660,3996780⟩,
  ⟨3726610,3996734⟩,
  ⟨3726559,3996687⟩,
  ⟨3726509,3996641⟩
]

theorem screenB531900Block10144_10176 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10144 screenB531900Boundary10176 screenB531900Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 10144 screenB531900Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows10176_10208 : List CellEndpoint := [
  ⟨3726459,3996594⟩,
  ⟨3726408,3996547⟩,
  ⟨3726358,3996501⟩,
  ⟨3726307,3996454⟩,
  ⟨3726257,3996408⟩,
  ⟨3726206,3996361⟩,
  ⟨3726156,3996315⟩,
  ⟨3726106,3996268⟩,
  ⟨3726055,3996222⟩,
  ⟨3726005,3996175⟩,
  ⟨3725954,3996129⟩,
  ⟨3725904,3996082⟩,
  ⟨3725854,3996036⟩,
  ⟨3725803,3995989⟩,
  ⟨3725753,3995943⟩,
  ⟨3725702,3995896⟩,
  ⟨3725652,3995850⟩,
  ⟨3725602,3995803⟩,
  ⟨3725551,3995757⟩,
  ⟨3725501,3995710⟩,
  ⟨3725450,3995664⟩,
  ⟨3725400,3995617⟩,
  ⟨3725350,3995571⟩,
  ⟨3725299,3995524⟩,
  ⟨3725249,3995478⟩,
  ⟨3725199,3995432⟩,
  ⟨3725148,3995385⟩,
  ⟨3725098,3995339⟩,
  ⟨3725048,3995292⟩,
  ⟨3724997,3995246⟩,
  ⟨3724947,3995199⟩,
  ⟨3724897,3995153⟩
]

theorem screenB531900Block10176_10208 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10176 screenB531900Boundary10208 screenB531900Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 10176 screenB531900Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows10208_10240 : List CellEndpoint := [
  ⟨3724846,3995107⟩,
  ⟨3724796,3995060⟩,
  ⟨3724746,3995014⟩,
  ⟨3724696,3994967⟩,
  ⟨3724645,3994921⟩,
  ⟨3724595,3994875⟩,
  ⟨3724545,3994828⟩,
  ⟨3724494,3994782⟩,
  ⟨3724444,3994735⟩,
  ⟨3724394,3994689⟩,
  ⟨3724343,3994643⟩,
  ⟨3724293,3994596⟩,
  ⟨3724243,3994550⟩,
  ⟨3724193,3994503⟩,
  ⟨3724142,3994457⟩,
  ⟨3724092,3994411⟩,
  ⟨3724042,3994364⟩,
  ⟨3723992,3994318⟩,
  ⟨3723941,3994272⟩,
  ⟨3723891,3994225⟩,
  ⟨3723841,3994179⟩,
  ⟨3723791,3994133⟩,
  ⟨3723740,3994086⟩,
  ⟨3723690,3994040⟩,
  ⟨3723640,3993994⟩,
  ⟨3723590,3993947⟩,
  ⟨3723540,3993901⟩,
  ⟨3723489,3993855⟩,
  ⟨3723439,3993808⟩,
  ⟨3723389,3993762⟩,
  ⟨3723339,3993716⟩,
  ⟨3723289,3993670⟩
]

theorem screenB531900Block10208_10240 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10208 screenB531900Boundary10240 screenB531900Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 10208 screenB531900Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows09216_09280 : List CellEndpoint := screenB531900Rows09216_09248++screenB531900Rows09248_09280
theorem screenB531900Block09216_09280 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09216 screenB531900Boundary09280 screenB531900Rows09216_09280 :=
  screenB531900Block09216_09248.append screenB531900Block09248_09280

def screenB531900Rows09280_09344 : List CellEndpoint := screenB531900Rows09280_09312++screenB531900Rows09312_09344
theorem screenB531900Block09280_09344 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09280 screenB531900Boundary09344 screenB531900Rows09280_09344 :=
  screenB531900Block09280_09312.append screenB531900Block09312_09344

def screenB531900Rows09216_09344 : List CellEndpoint := screenB531900Rows09216_09280++screenB531900Rows09280_09344
theorem screenB531900Block09216_09344 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09216 screenB531900Boundary09344 screenB531900Rows09216_09344 :=
  screenB531900Block09216_09280.append screenB531900Block09280_09344

def screenB531900Rows09344_09408 : List CellEndpoint := screenB531900Rows09344_09376++screenB531900Rows09376_09408
theorem screenB531900Block09344_09408 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09344 screenB531900Boundary09408 screenB531900Rows09344_09408 :=
  screenB531900Block09344_09376.append screenB531900Block09376_09408

def screenB531900Rows09408_09472 : List CellEndpoint := screenB531900Rows09408_09440++screenB531900Rows09440_09472
theorem screenB531900Block09408_09472 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09408 screenB531900Boundary09472 screenB531900Rows09408_09472 :=
  screenB531900Block09408_09440.append screenB531900Block09440_09472

def screenB531900Rows09344_09472 : List CellEndpoint := screenB531900Rows09344_09408++screenB531900Rows09408_09472
theorem screenB531900Block09344_09472 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09344 screenB531900Boundary09472 screenB531900Rows09344_09472 :=
  screenB531900Block09344_09408.append screenB531900Block09408_09472

def screenB531900Rows09216_09472 : List CellEndpoint := screenB531900Rows09216_09344++screenB531900Rows09344_09472
theorem screenB531900Block09216_09472 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09216 screenB531900Boundary09472 screenB531900Rows09216_09472 :=
  screenB531900Block09216_09344.append screenB531900Block09344_09472

def screenB531900Rows09472_09536 : List CellEndpoint := screenB531900Rows09472_09504++screenB531900Rows09504_09536
theorem screenB531900Block09472_09536 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09472 screenB531900Boundary09536 screenB531900Rows09472_09536 :=
  screenB531900Block09472_09504.append screenB531900Block09504_09536

def screenB531900Rows09536_09600 : List CellEndpoint := screenB531900Rows09536_09568++screenB531900Rows09568_09600
theorem screenB531900Block09536_09600 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09536 screenB531900Boundary09600 screenB531900Rows09536_09600 :=
  screenB531900Block09536_09568.append screenB531900Block09568_09600

def screenB531900Rows09472_09600 : List CellEndpoint := screenB531900Rows09472_09536++screenB531900Rows09536_09600
theorem screenB531900Block09472_09600 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09472 screenB531900Boundary09600 screenB531900Rows09472_09600 :=
  screenB531900Block09472_09536.append screenB531900Block09536_09600

def screenB531900Rows09600_09664 : List CellEndpoint := screenB531900Rows09600_09632++screenB531900Rows09632_09664
theorem screenB531900Block09600_09664 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09600 screenB531900Boundary09664 screenB531900Rows09600_09664 :=
  screenB531900Block09600_09632.append screenB531900Block09632_09664

def screenB531900Rows09664_09728 : List CellEndpoint := screenB531900Rows09664_09696++screenB531900Rows09696_09728
theorem screenB531900Block09664_09728 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09664 screenB531900Boundary09728 screenB531900Rows09664_09728 :=
  screenB531900Block09664_09696.append screenB531900Block09696_09728

def screenB531900Rows09600_09728 : List CellEndpoint := screenB531900Rows09600_09664++screenB531900Rows09664_09728
theorem screenB531900Block09600_09728 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09600 screenB531900Boundary09728 screenB531900Rows09600_09728 :=
  screenB531900Block09600_09664.append screenB531900Block09664_09728

def screenB531900Rows09472_09728 : List CellEndpoint := screenB531900Rows09472_09600++screenB531900Rows09600_09728
theorem screenB531900Block09472_09728 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09472 screenB531900Boundary09728 screenB531900Rows09472_09728 :=
  screenB531900Block09472_09600.append screenB531900Block09600_09728

def screenB531900Rows09216_09728 : List CellEndpoint := screenB531900Rows09216_09472++screenB531900Rows09472_09728
theorem screenB531900Block09216_09728 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09216 screenB531900Boundary09728 screenB531900Rows09216_09728 :=
  screenB531900Block09216_09472.append screenB531900Block09472_09728

def screenB531900Rows09728_09792 : List CellEndpoint := screenB531900Rows09728_09760++screenB531900Rows09760_09792
theorem screenB531900Block09728_09792 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09728 screenB531900Boundary09792 screenB531900Rows09728_09792 :=
  screenB531900Block09728_09760.append screenB531900Block09760_09792

def screenB531900Rows09792_09856 : List CellEndpoint := screenB531900Rows09792_09824++screenB531900Rows09824_09856
theorem screenB531900Block09792_09856 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09792 screenB531900Boundary09856 screenB531900Rows09792_09856 :=
  screenB531900Block09792_09824.append screenB531900Block09824_09856

def screenB531900Rows09728_09856 : List CellEndpoint := screenB531900Rows09728_09792++screenB531900Rows09792_09856
theorem screenB531900Block09728_09856 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09728 screenB531900Boundary09856 screenB531900Rows09728_09856 :=
  screenB531900Block09728_09792.append screenB531900Block09792_09856

def screenB531900Rows09856_09920 : List CellEndpoint := screenB531900Rows09856_09888++screenB531900Rows09888_09920
theorem screenB531900Block09856_09920 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09856 screenB531900Boundary09920 screenB531900Rows09856_09920 :=
  screenB531900Block09856_09888.append screenB531900Block09888_09920

def screenB531900Rows09920_09984 : List CellEndpoint := screenB531900Rows09920_09952++screenB531900Rows09952_09984
theorem screenB531900Block09920_09984 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09920 screenB531900Boundary09984 screenB531900Rows09920_09984 :=
  screenB531900Block09920_09952.append screenB531900Block09952_09984

def screenB531900Rows09856_09984 : List CellEndpoint := screenB531900Rows09856_09920++screenB531900Rows09920_09984
theorem screenB531900Block09856_09984 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09856 screenB531900Boundary09984 screenB531900Rows09856_09984 :=
  screenB531900Block09856_09920.append screenB531900Block09920_09984

def screenB531900Rows09728_09984 : List CellEndpoint := screenB531900Rows09728_09856++screenB531900Rows09856_09984
theorem screenB531900Block09728_09984 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09728 screenB531900Boundary09984 screenB531900Rows09728_09984 :=
  screenB531900Block09728_09856.append screenB531900Block09856_09984

def screenB531900Rows09984_10048 : List CellEndpoint := screenB531900Rows09984_10016++screenB531900Rows10016_10048
theorem screenB531900Block09984_10048 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09984 screenB531900Boundary10048 screenB531900Rows09984_10048 :=
  screenB531900Block09984_10016.append screenB531900Block10016_10048

def screenB531900Rows10048_10112 : List CellEndpoint := screenB531900Rows10048_10080++screenB531900Rows10080_10112
theorem screenB531900Block10048_10112 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10048 screenB531900Boundary10112 screenB531900Rows10048_10112 :=
  screenB531900Block10048_10080.append screenB531900Block10080_10112

def screenB531900Rows09984_10112 : List CellEndpoint := screenB531900Rows09984_10048++screenB531900Rows10048_10112
theorem screenB531900Block09984_10112 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09984 screenB531900Boundary10112 screenB531900Rows09984_10112 :=
  screenB531900Block09984_10048.append screenB531900Block10048_10112

def screenB531900Rows10112_10176 : List CellEndpoint := screenB531900Rows10112_10144++screenB531900Rows10144_10176
theorem screenB531900Block10112_10176 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10112 screenB531900Boundary10176 screenB531900Rows10112_10176 :=
  screenB531900Block10112_10144.append screenB531900Block10144_10176

def screenB531900Rows10176_10240 : List CellEndpoint := screenB531900Rows10176_10208++screenB531900Rows10208_10240
theorem screenB531900Block10176_10240 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10176 screenB531900Boundary10240 screenB531900Rows10176_10240 :=
  screenB531900Block10176_10208.append screenB531900Block10208_10240

def screenB531900Rows10112_10240 : List CellEndpoint := screenB531900Rows10112_10176++screenB531900Rows10176_10240
theorem screenB531900Block10112_10240 : GridCertificateBlock screenB531900Parameters screenB531900Boundary10112 screenB531900Boundary10240 screenB531900Rows10112_10240 :=
  screenB531900Block10112_10176.append screenB531900Block10176_10240

def screenB531900Rows09984_10240 : List CellEndpoint := screenB531900Rows09984_10112++screenB531900Rows10112_10240
theorem screenB531900Block09984_10240 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09984 screenB531900Boundary10240 screenB531900Rows09984_10240 :=
  screenB531900Block09984_10112.append screenB531900Block10112_10240

def screenB531900Rows09728_10240 : List CellEndpoint := screenB531900Rows09728_09984++screenB531900Rows09984_10240
theorem screenB531900Block09728_10240 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09728 screenB531900Boundary10240 screenB531900Rows09728_10240 :=
  screenB531900Block09728_09984.append screenB531900Block09984_10240

def screenB531900Rows09216_10240 : List CellEndpoint := screenB531900Rows09216_09728++screenB531900Rows09728_10240
theorem screenB531900Block09216_10240 : GridCertificateBlock screenB531900Parameters screenB531900Boundary09216 screenB531900Boundary10240 screenB531900Rows09216_10240 :=
  screenB531900Block09216_09728.append screenB531900Block09728_10240

end V8.RealModel.ScreenGrid
