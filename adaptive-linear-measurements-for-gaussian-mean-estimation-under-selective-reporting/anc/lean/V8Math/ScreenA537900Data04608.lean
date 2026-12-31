import V8Math.ScreenA537900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA537900Rows04608_04640 : List CellEndpoint := [
  ⟨4112737,4359648⟩,
  ⟨4112637,4359553⟩,
  ⟨4112537,4359458⟩,
  ⟨4112436,4359363⟩,
  ⟨4112336,4359268⟩,
  ⟨4112236,4359173⟩,
  ⟨4112136,4359079⟩,
  ⟨4112036,4358984⟩,
  ⟨4111936,4358889⟩,
  ⟨4111836,4358794⟩,
  ⟨4111736,4358699⟩,
  ⟨4111636,4358604⟩,
  ⟨4111536,4358510⟩,
  ⟨4111437,4358415⟩,
  ⟨4111337,4358320⟩,
  ⟨4111237,4358225⟩,
  ⟨4111137,4358131⟩,
  ⟨4111037,4358036⟩,
  ⟨4110937,4357941⟩,
  ⟨4110838,4357847⟩,
  ⟨4110738,4357752⟩,
  ⟨4110638,4357658⟩,
  ⟨4110538,4357563⟩,
  ⟨4110439,4357468⟩,
  ⟨4110339,4357374⟩,
  ⟨4110239,4357279⟩,
  ⟨4110140,4357185⟩,
  ⟨4110040,4357090⟩,
  ⟨4109940,4356996⟩,
  ⟨4109841,4356901⟩,
  ⟨4109741,4356807⟩,
  ⟨4109642,4356713⟩
]

theorem screenA537900Block04608_04640 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04608 screenA537900Boundary04640 screenA537900Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 4608 screenA537900Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows04640_04672 : List CellEndpoint := [
  ⟨4109542,4356618⟩,
  ⟨4109443,4356524⟩,
  ⟨4109343,4356429⟩,
  ⟨4109244,4356335⟩,
  ⟨4109144,4356241⟩,
  ⟨4109045,4356146⟩,
  ⟨4108945,4356052⟩,
  ⟨4108846,4355958⟩,
  ⟨4108746,4355864⟩,
  ⟨4108647,4355769⟩,
  ⟨4108548,4355675⟩,
  ⟨4108448,4355581⟩,
  ⟨4108349,4355487⟩,
  ⟨4108250,4355393⟩,
  ⟨4108151,4355299⟩,
  ⟨4108051,4355204⟩,
  ⟨4107952,4355110⟩,
  ⟨4107853,4355016⟩,
  ⟨4107754,4354922⟩,
  ⟨4107654,4354828⟩,
  ⟨4107555,4354734⟩,
  ⟨4107456,4354640⟩,
  ⟨4107357,4354546⟩,
  ⟨4107258,4354452⟩,
  ⟨4107159,4354358⟩,
  ⟨4107060,4354264⟩,
  ⟨4106961,4354170⟩,
  ⟨4106862,4354076⟩,
  ⟨4106763,4353983⟩,
  ⟨4106664,4353889⟩,
  ⟨4106565,4353795⟩,
  ⟨4106466,4353701⟩
]

theorem screenA537900Block04640_04672 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04640 screenA537900Boundary04672 screenA537900Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 4640 screenA537900Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows04672_04704 : List CellEndpoint := [
  ⟨4106367,4353607⟩,
  ⟨4106268,4353513⟩,
  ⟨4106169,4353420⟩,
  ⟨4106070,4353326⟩,
  ⟨4105971,4353232⟩,
  ⟨4105873,4353138⟩,
  ⟨4105774,4353045⟩,
  ⟨4105675,4352951⟩,
  ⟨4105576,4352857⟩,
  ⟨4105477,4352764⟩,
  ⟨4105379,4352670⟩,
  ⟨4105280,4352576⟩,
  ⟨4105181,4352483⟩,
  ⟨4105083,4352389⟩,
  ⟨4104984,4352296⟩,
  ⟨4104885,4352202⟩,
  ⟨4104787,4352109⟩,
  ⟨4104688,4352015⟩,
  ⟨4104590,4351922⟩,
  ⟨4104491,4351828⟩,
  ⟨4104392,4351735⟩,
  ⟨4104294,4351641⟩,
  ⟨4104195,4351548⟩,
  ⟨4104097,4351455⟩,
  ⟨4103998,4351361⟩,
  ⟨4103900,4351268⟩,
  ⟨4103802,4351175⟩,
  ⟨4103703,4351081⟩,
  ⟨4103605,4350988⟩,
  ⟨4103506,4350895⟩,
  ⟨4103408,4350801⟩,
  ⟨4103310,4350708⟩
]

theorem screenA537900Block04672_04704 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04672 screenA537900Boundary04704 screenA537900Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 4672 screenA537900Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows04704_04736 : List CellEndpoint := [
  ⟨4103211,4350615⟩,
  ⟨4103113,4350522⟩,
  ⟨4103015,4350428⟩,
  ⟨4102916,4350335⟩,
  ⟨4102818,4350242⟩,
  ⟨4102720,4350149⟩,
  ⟨4102622,4350056⟩,
  ⟨4102524,4349963⟩,
  ⟨4102425,4349870⟩,
  ⟨4102327,4349777⟩,
  ⟨4102229,4349684⟩,
  ⟨4102131,4349591⟩,
  ⟨4102033,4349498⟩,
  ⟨4101935,4349405⟩,
  ⟨4101837,4349312⟩,
  ⟨4101739,4349219⟩,
  ⟨4101641,4349126⟩,
  ⟨4101543,4349033⟩,
  ⟨4101445,4348940⟩,
  ⟨4101347,4348847⟩,
  ⟨4101249,4348754⟩,
  ⟨4101151,4348661⟩,
  ⟨4101053,4348568⟩,
  ⟨4100955,4348476⟩,
  ⟨4100857,4348383⟩,
  ⟨4100759,4348290⟩,
  ⟨4100662,4348197⟩,
  ⟨4100564,4348104⟩,
  ⟨4100466,4348012⟩,
  ⟨4100368,4347919⟩,
  ⟨4100270,4347826⟩,
  ⟨4100173,4347734⟩
]

theorem screenA537900Block04704_04736 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04704 screenA537900Boundary04736 screenA537900Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 4704 screenA537900Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows04736_04768 : List CellEndpoint := [
  ⟨4100075,4347641⟩,
  ⟨4099977,4347548⟩,
  ⟨4099880,4347456⟩,
  ⟨4099782,4347363⟩,
  ⟨4099684,4347271⟩,
  ⟨4099587,4347178⟩,
  ⟨4099489,4347085⟩,
  ⟨4099391,4346993⟩,
  ⟨4099294,4346900⟩,
  ⟨4099196,4346808⟩,
  ⟨4099099,4346715⟩,
  ⟨4099001,4346623⟩,
  ⟨4098904,4346530⟩,
  ⟨4098806,4346438⟩,
  ⟨4098709,4346346⟩,
  ⟨4098611,4346253⟩,
  ⟨4098514,4346161⟩,
  ⟨4098416,4346069⟩,
  ⟨4098319,4345976⟩,
  ⟨4098222,4345884⟩,
  ⟨4098124,4345792⟩,
  ⟨4098027,4345699⟩,
  ⟨4097930,4345607⟩,
  ⟨4097832,4345515⟩,
  ⟨4097735,4345423⟩,
  ⟨4097638,4345330⟩,
  ⟨4097541,4345238⟩,
  ⟨4097443,4345146⟩,
  ⟨4097346,4345054⟩,
  ⟨4097249,4344962⟩,
  ⟨4097152,4344869⟩,
  ⟨4097055,4344777⟩
]

theorem screenA537900Block04736_04768 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04736 screenA537900Boundary04768 screenA537900Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 4736 screenA537900Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows04768_04800 : List CellEndpoint := [
  ⟨4096957,4344685⟩,
  ⟨4096860,4344593⟩,
  ⟨4096763,4344501⟩,
  ⟨4096666,4344409⟩,
  ⟨4096569,4344317⟩,
  ⟨4096472,4344225⟩,
  ⟨4096375,4344133⟩,
  ⟨4096278,4344041⟩,
  ⟨4096181,4343949⟩,
  ⟨4096084,4343857⟩,
  ⟨4095987,4343765⟩,
  ⟨4095890,4343673⟩,
  ⟨4095793,4343582⟩,
  ⟨4095696,4343490⟩,
  ⟨4095599,4343398⟩,
  ⟨4095503,4343306⟩,
  ⟨4095406,4343214⟩,
  ⟨4095309,4343122⟩,
  ⟨4095212,4343031⟩,
  ⟨4095115,4342939⟩,
  ⟨4095018,4342847⟩,
  ⟨4094922,4342755⟩,
  ⟨4094825,4342664⟩,
  ⟨4094728,4342572⟩,
  ⟨4094632,4342480⟩,
  ⟨4094535,4342389⟩,
  ⟨4094438,4342297⟩,
  ⟨4094342,4342205⟩,
  ⟨4094245,4342114⟩,
  ⟨4094148,4342022⟩,
  ⟨4094052,4341931⟩,
  ⟨4093955,4341839⟩
]

theorem screenA537900Block04768_04800 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04768 screenA537900Boundary04800 screenA537900Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 4768 screenA537900Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows04800_04832 : List CellEndpoint := [
  ⟨4093859,4341748⟩,
  ⟨4093762,4341656⟩,
  ⟨4093666,4341564⟩,
  ⟨4093569,4341473⟩,
  ⟨4093473,4341382⟩,
  ⟨4093376,4341290⟩,
  ⟨4093280,4341199⟩,
  ⟨4093183,4341107⟩,
  ⟨4093087,4341016⟩,
  ⟨4092990,4340924⟩,
  ⟨4092894,4340833⟩,
  ⟨4092798,4340742⟩,
  ⟨4092701,4340650⟩,
  ⟨4092605,4340559⟩,
  ⟨4092509,4340468⟩,
  ⟨4092412,4340377⟩,
  ⟨4092316,4340285⟩,
  ⟨4092220,4340194⟩,
  ⟨4092124,4340103⟩,
  ⟨4092027,4340012⟩,
  ⟨4091931,4339920⟩,
  ⟨4091835,4339829⟩,
  ⟨4091739,4339738⟩,
  ⟨4091643,4339647⟩,
  ⟨4091547,4339556⟩,
  ⟨4091451,4339465⟩,
  ⟨4091354,4339374⟩,
  ⟨4091258,4339283⟩,
  ⟨4091162,4339192⟩,
  ⟨4091066,4339100⟩,
  ⟨4090970,4339009⟩,
  ⟨4090874,4338918⟩
]

theorem screenA537900Block04800_04832 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04800 screenA537900Boundary04832 screenA537900Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 4800 screenA537900Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows04832_04864 : List CellEndpoint := [
  ⟨4090778,4338827⟩,
  ⟨4090682,4338736⟩,
  ⟨4090586,4338646⟩,
  ⟨4090490,4338555⟩,
  ⟨4090395,4338464⟩,
  ⟨4090299,4338373⟩,
  ⟨4090203,4338282⟩,
  ⟨4090107,4338191⟩,
  ⟨4090011,4338100⟩,
  ⟨4089915,4338009⟩,
  ⟨4089819,4337919⟩,
  ⟨4089724,4337828⟩,
  ⟨4089628,4337737⟩,
  ⟨4089532,4337646⟩,
  ⟨4089436,4337555⟩,
  ⟨4089341,4337465⟩,
  ⟨4089245,4337374⟩,
  ⟨4089149,4337283⟩,
  ⟨4089054,4337193⟩,
  ⟨4088958,4337102⟩,
  ⟨4088862,4337011⟩,
  ⟨4088767,4336921⟩,
  ⟨4088671,4336830⟩,
  ⟨4088576,4336739⟩,
  ⟨4088480,4336649⟩,
  ⟨4088384,4336558⟩,
  ⟨4088289,4336468⟩,
  ⟨4088193,4336377⟩,
  ⟨4088098,4336287⟩,
  ⟨4088003,4336196⟩,
  ⟨4087907,4336106⟩,
  ⟨4087812,4336015⟩
]

theorem screenA537900Block04832_04864 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04832 screenA537900Boundary04864 screenA537900Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 4832 screenA537900Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows04864_04896 : List CellEndpoint := [
  ⟨4087716,4335925⟩,
  ⟨4087621,4335834⟩,
  ⟨4087525,4335744⟩,
  ⟨4087430,4335654⟩,
  ⟨4087335,4335563⟩,
  ⟨4087239,4335473⟩,
  ⟨4087144,4335383⟩,
  ⟨4087049,4335292⟩,
  ⟨4086953,4335202⟩,
  ⟨4086858,4335112⟩,
  ⟨4086763,4335021⟩,
  ⟨4086668,4334931⟩,
  ⟨4086573,4334841⟩,
  ⟨4086477,4334751⟩,
  ⟨4086382,4334660⟩,
  ⟨4086287,4334570⟩,
  ⟨4086192,4334480⟩,
  ⟨4086097,4334390⟩,
  ⟨4086002,4334300⟩,
  ⟨4085907,4334210⟩,
  ⟨4085812,4334120⟩,
  ⟨4085716,4334030⟩,
  ⟨4085621,4333939⟩,
  ⟨4085526,4333849⟩,
  ⟨4085431,4333759⟩,
  ⟨4085336,4333669⟩,
  ⟨4085241,4333579⟩,
  ⟨4085147,4333489⟩,
  ⟨4085052,4333399⟩,
  ⟨4084957,4333309⟩,
  ⟨4084862,4333219⟩,
  ⟨4084767,4333130⟩
]

theorem screenA537900Block04864_04896 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04864 screenA537900Boundary04896 screenA537900Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 4864 screenA537900Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows04896_04928 : List CellEndpoint := [
  ⟨4084672,4333040⟩,
  ⟨4084577,4332950⟩,
  ⟨4084482,4332860⟩,
  ⟨4084388,4332770⟩,
  ⟨4084293,4332680⟩,
  ⟨4084198,4332590⟩,
  ⟨4084103,4332501⟩,
  ⟨4084009,4332411⟩,
  ⟨4083914,4332321⟩,
  ⟨4083819,4332231⟩,
  ⟨4083724,4332141⟩,
  ⟨4083630,4332052⟩,
  ⟨4083535,4331962⟩,
  ⟨4083441,4331872⟩,
  ⟨4083346,4331783⟩,
  ⟨4083251,4331693⟩,
  ⟨4083157,4331603⟩,
  ⟨4083062,4331514⟩,
  ⟨4082968,4331424⟩,
  ⟨4082873,4331335⟩,
  ⟨4082779,4331245⟩,
  ⟨4082684,4331155⟩,
  ⟨4082590,4331066⟩,
  ⟨4082495,4330976⟩,
  ⟨4082401,4330887⟩,
  ⟨4082306,4330797⟩,
  ⟨4082212,4330708⟩,
  ⟨4082117,4330618⟩,
  ⟨4082023,4330529⟩,
  ⟨4081929,4330440⟩,
  ⟨4081834,4330350⟩,
  ⟨4081740,4330261⟩
]

theorem screenA537900Block04896_04928 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04896 screenA537900Boundary04928 screenA537900Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 4896 screenA537900Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows04928_04960 : List CellEndpoint := [
  ⟨4081646,4330171⟩,
  ⟨4081551,4330082⟩,
  ⟨4081457,4329993⟩,
  ⟨4081363,4329903⟩,
  ⟨4081269,4329814⟩,
  ⟨4081174,4329725⟩,
  ⟨4081080,4329635⟩,
  ⟨4080986,4329546⟩,
  ⟨4080892,4329457⟩,
  ⟨4080798,4329368⟩,
  ⟨4080704,4329279⟩,
  ⟨4080610,4329189⟩,
  ⟨4080515,4329100⟩,
  ⟨4080421,4329011⟩,
  ⟨4080327,4328922⟩,
  ⟨4080233,4328833⟩,
  ⟨4080139,4328744⟩,
  ⟨4080045,4328655⟩,
  ⟨4079951,4328565⟩,
  ⟨4079857,4328476⟩,
  ⟨4079763,4328387⟩,
  ⟨4079669,4328298⟩,
  ⟨4079575,4328209⟩,
  ⟨4079481,4328120⟩,
  ⟨4079388,4328031⟩,
  ⟨4079294,4327942⟩,
  ⟨4079200,4327853⟩,
  ⟨4079106,4327764⟩,
  ⟨4079012,4327676⟩,
  ⟨4078918,4327587⟩,
  ⟨4078825,4327498⟩,
  ⟨4078731,4327409⟩
]

theorem screenA537900Block04928_04960 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04928 screenA537900Boundary04960 screenA537900Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 4928 screenA537900Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows04960_04992 : List CellEndpoint := [
  ⟨4078637,4327320⟩,
  ⟨4078543,4327231⟩,
  ⟨4078449,4327142⟩,
  ⟨4078356,4327054⟩,
  ⟨4078262,4326965⟩,
  ⟨4078168,4326876⟩,
  ⟨4078075,4326787⟩,
  ⟨4077981,4326699⟩,
  ⟨4077887,4326610⟩,
  ⟨4077794,4326521⟩,
  ⟨4077700,4326432⟩,
  ⟨4077607,4326344⟩,
  ⟨4077513,4326255⟩,
  ⟨4077420,4326166⟩,
  ⟨4077326,4326078⟩,
  ⟨4077233,4325989⟩,
  ⟨4077139,4325901⟩,
  ⟨4077046,4325812⟩,
  ⟨4076952,4325723⟩,
  ⟨4076859,4325635⟩,
  ⟨4076765,4325546⟩,
  ⟨4076672,4325458⟩,
  ⟨4076578,4325369⟩,
  ⟨4076485,4325281⟩,
  ⟨4076392,4325192⟩,
  ⟨4076298,4325104⟩,
  ⟨4076205,4325016⟩,
  ⟨4076112,4324927⟩,
  ⟨4076018,4324839⟩,
  ⟨4075925,4324750⟩,
  ⟨4075832,4324662⟩,
  ⟨4075739,4324574⟩
]

theorem screenA537900Block04960_04992 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04960 screenA537900Boundary04992 screenA537900Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 4960 screenA537900Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows04992_05024 : List CellEndpoint := [
  ⟨4075646,4324485⟩,
  ⟨4075552,4324397⟩,
  ⟨4075459,4324309⟩,
  ⟨4075366,4324220⟩,
  ⟨4075273,4324132⟩,
  ⟨4075180,4324044⟩,
  ⟨4075087,4323956⟩,
  ⟨4074993,4323867⟩,
  ⟨4074900,4323779⟩,
  ⟨4074807,4323691⟩,
  ⟨4074714,4323603⟩,
  ⟨4074621,4323515⟩,
  ⟨4074528,4323427⟩,
  ⟨4074435,4323338⟩,
  ⟨4074342,4323250⟩,
  ⟨4074249,4323162⟩,
  ⟨4074156,4323074⟩,
  ⟨4074063,4322986⟩,
  ⟨4073970,4322898⟩,
  ⟨4073877,4322810⟩,
  ⟨4073785,4322722⟩,
  ⟨4073692,4322634⟩,
  ⟨4073599,4322546⟩,
  ⟨4073506,4322458⟩,
  ⟨4073413,4322370⟩,
  ⟨4073320,4322282⟩,
  ⟨4073228,4322194⟩,
  ⟨4073135,4322106⟩,
  ⟨4073042,4322018⟩,
  ⟨4072949,4321930⟩,
  ⟨4072857,4321843⟩,
  ⟨4072764,4321755⟩
]

theorem screenA537900Block04992_05024 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04992 screenA537900Boundary05024 screenA537900Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 4992 screenA537900Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows05024_05056 : List CellEndpoint := [
  ⟨4072671,4321667⟩,
  ⟨4072578,4321579⟩,
  ⟨4072486,4321491⟩,
  ⟨4072393,4321404⟩,
  ⟨4072301,4321316⟩,
  ⟨4072208,4321228⟩,
  ⟨4072115,4321140⟩,
  ⟨4072023,4321053⟩,
  ⟨4071930,4320965⟩,
  ⟨4071838,4320877⟩,
  ⟨4071745,4320790⟩,
  ⟨4071653,4320702⟩,
  ⟨4071560,4320614⟩,
  ⟨4071468,4320527⟩,
  ⟨4071375,4320439⟩,
  ⟨4071283,4320351⟩,
  ⟨4071190,4320264⟩,
  ⟨4071098,4320176⟩,
  ⟨4071006,4320089⟩,
  ⟨4070913,4320001⟩,
  ⟨4070821,4319914⟩,
  ⟨4070728,4319826⟩,
  ⟨4070636,4319739⟩,
  ⟨4070544,4319651⟩,
  ⟨4070452,4319564⟩,
  ⟨4070359,4319476⟩,
  ⟨4070267,4319389⟩,
  ⟨4070175,4319302⟩,
  ⟨4070082,4319214⟩,
  ⟨4069990,4319127⟩,
  ⟨4069898,4319040⟩,
  ⟨4069806,4318952⟩
]

theorem screenA537900Block05024_05056 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05024 screenA537900Boundary05056 screenA537900Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 5024 screenA537900Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows05056_05088 : List CellEndpoint := [
  ⟨4069714,4318865⟩,
  ⟨4069622,4318778⟩,
  ⟨4069529,4318690⟩,
  ⟨4069437,4318603⟩,
  ⟨4069345,4318516⟩,
  ⟨4069253,4318429⟩,
  ⟨4069161,4318341⟩,
  ⟨4069069,4318254⟩,
  ⟨4068977,4318167⟩,
  ⟨4068885,4318080⟩,
  ⟨4068793,4317993⟩,
  ⟨4068701,4317905⟩,
  ⟨4068609,4317818⟩,
  ⟨4068517,4317731⟩,
  ⟨4068425,4317644⟩,
  ⟨4068333,4317557⟩,
  ⟨4068241,4317470⟩,
  ⟨4068149,4317383⟩,
  ⟨4068058,4317296⟩,
  ⟨4067966,4317209⟩,
  ⟨4067874,4317122⟩,
  ⟨4067782,4317035⟩,
  ⟨4067690,4316948⟩,
  ⟨4067598,4316861⟩,
  ⟨4067507,4316774⟩,
  ⟨4067415,4316687⟩,
  ⟨4067323,4316600⟩,
  ⟨4067231,4316513⟩,
  ⟨4067140,4316426⟩,
  ⟨4067048,4316339⟩,
  ⟨4066956,4316253⟩,
  ⟨4066865,4316166⟩
]

theorem screenA537900Block05056_05088 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05056 screenA537900Boundary05088 screenA537900Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 5056 screenA537900Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows05088_05120 : List CellEndpoint := [
  ⟨4066773,4316079⟩,
  ⟨4066681,4315992⟩,
  ⟨4066590,4315905⟩,
  ⟨4066498,4315818⟩,
  ⟨4066407,4315732⟩,
  ⟨4066315,4315645⟩,
  ⟨4066223,4315558⟩,
  ⟨4066132,4315472⟩,
  ⟨4066040,4315385⟩,
  ⟨4065949,4315298⟩,
  ⟨4065857,4315211⟩,
  ⟨4065766,4315125⟩,
  ⟨4065674,4315038⟩,
  ⟨4065583,4314952⟩,
  ⟨4065492,4314865⟩,
  ⟨4065400,4314778⟩,
  ⟨4065309,4314692⟩,
  ⟨4065217,4314605⟩,
  ⟨4065126,4314519⟩,
  ⟨4065035,4314432⟩,
  ⟨4064943,4314346⟩,
  ⟨4064852,4314259⟩,
  ⟨4064761,4314173⟩,
  ⟨4064670,4314086⟩,
  ⟨4064578,4314000⟩,
  ⟨4064487,4313913⟩,
  ⟨4064396,4313827⟩,
  ⟨4064305,4313740⟩,
  ⟨4064213,4313654⟩,
  ⟨4064122,4313568⟩,
  ⟨4064031,4313481⟩,
  ⟨4063940,4313395⟩
]

theorem screenA537900Block05088_05120 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05088 screenA537900Boundary05120 screenA537900Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 5088 screenA537900Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows04608_04672 : List CellEndpoint := screenA537900Rows04608_04640++screenA537900Rows04640_04672
theorem screenA537900Block04608_04672 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04608 screenA537900Boundary04672 screenA537900Rows04608_04672 :=
  screenA537900Block04608_04640.append screenA537900Block04640_04672

def screenA537900Rows04672_04736 : List CellEndpoint := screenA537900Rows04672_04704++screenA537900Rows04704_04736
theorem screenA537900Block04672_04736 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04672 screenA537900Boundary04736 screenA537900Rows04672_04736 :=
  screenA537900Block04672_04704.append screenA537900Block04704_04736

def screenA537900Rows04608_04736 : List CellEndpoint := screenA537900Rows04608_04672++screenA537900Rows04672_04736
theorem screenA537900Block04608_04736 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04608 screenA537900Boundary04736 screenA537900Rows04608_04736 :=
  screenA537900Block04608_04672.append screenA537900Block04672_04736

def screenA537900Rows04736_04800 : List CellEndpoint := screenA537900Rows04736_04768++screenA537900Rows04768_04800
theorem screenA537900Block04736_04800 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04736 screenA537900Boundary04800 screenA537900Rows04736_04800 :=
  screenA537900Block04736_04768.append screenA537900Block04768_04800

def screenA537900Rows04800_04864 : List CellEndpoint := screenA537900Rows04800_04832++screenA537900Rows04832_04864
theorem screenA537900Block04800_04864 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04800 screenA537900Boundary04864 screenA537900Rows04800_04864 :=
  screenA537900Block04800_04832.append screenA537900Block04832_04864

def screenA537900Rows04736_04864 : List CellEndpoint := screenA537900Rows04736_04800++screenA537900Rows04800_04864
theorem screenA537900Block04736_04864 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04736 screenA537900Boundary04864 screenA537900Rows04736_04864 :=
  screenA537900Block04736_04800.append screenA537900Block04800_04864

def screenA537900Rows04608_04864 : List CellEndpoint := screenA537900Rows04608_04736++screenA537900Rows04736_04864
theorem screenA537900Block04608_04864 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04608 screenA537900Boundary04864 screenA537900Rows04608_04864 :=
  screenA537900Block04608_04736.append screenA537900Block04736_04864

def screenA537900Rows04864_04928 : List CellEndpoint := screenA537900Rows04864_04896++screenA537900Rows04896_04928
theorem screenA537900Block04864_04928 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04864 screenA537900Boundary04928 screenA537900Rows04864_04928 :=
  screenA537900Block04864_04896.append screenA537900Block04896_04928

def screenA537900Rows04928_04992 : List CellEndpoint := screenA537900Rows04928_04960++screenA537900Rows04960_04992
theorem screenA537900Block04928_04992 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04928 screenA537900Boundary04992 screenA537900Rows04928_04992 :=
  screenA537900Block04928_04960.append screenA537900Block04960_04992

def screenA537900Rows04864_04992 : List CellEndpoint := screenA537900Rows04864_04928++screenA537900Rows04928_04992
theorem screenA537900Block04864_04992 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04864 screenA537900Boundary04992 screenA537900Rows04864_04992 :=
  screenA537900Block04864_04928.append screenA537900Block04928_04992

def screenA537900Rows04992_05056 : List CellEndpoint := screenA537900Rows04992_05024++screenA537900Rows05024_05056
theorem screenA537900Block04992_05056 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04992 screenA537900Boundary05056 screenA537900Rows04992_05056 :=
  screenA537900Block04992_05024.append screenA537900Block05024_05056

def screenA537900Rows05056_05120 : List CellEndpoint := screenA537900Rows05056_05088++screenA537900Rows05088_05120
theorem screenA537900Block05056_05120 : GridCertificateBlock screenA537900Parameters screenA537900Boundary05056 screenA537900Boundary05120 screenA537900Rows05056_05120 :=
  screenA537900Block05056_05088.append screenA537900Block05088_05120

def screenA537900Rows04992_05120 : List CellEndpoint := screenA537900Rows04992_05056++screenA537900Rows05056_05120
theorem screenA537900Block04992_05120 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04992 screenA537900Boundary05120 screenA537900Rows04992_05120 :=
  screenA537900Block04992_05056.append screenA537900Block05056_05120

def screenA537900Rows04864_05120 : List CellEndpoint := screenA537900Rows04864_04992++screenA537900Rows04992_05120
theorem screenA537900Block04864_05120 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04864 screenA537900Boundary05120 screenA537900Rows04864_05120 :=
  screenA537900Block04864_04992.append screenA537900Block04992_05120

def screenA537900Rows04608_05120 : List CellEndpoint := screenA537900Rows04608_04864++screenA537900Rows04864_05120
theorem screenA537900Block04608_05120 : GridCertificateBlock screenA537900Parameters screenA537900Boundary04608 screenA537900Boundary05120 screenA537900Rows04608_05120 :=
  screenA537900Block04608_04864.append screenA537900Block04864_05120

end V8.RealModel.ScreenGrid
