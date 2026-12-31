import V8Math.ScreenA433200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA433200Rows03584_03616 : List CellEndpoint := [
  ⟨4175460,4419191⟩,
  ⟨4175333,4419071⟩,
  ⟨4175206,4418950⟩,
  ⟨4175080,4418830⟩,
  ⟨4174953,4418709⟩,
  ⟨4174826,4418589⟩,
  ⟨4174699,4418468⟩,
  ⟨4174572,4418348⟩,
  ⟨4174446,4418227⟩,
  ⟨4174319,4418107⟩,
  ⟨4174192,4417987⟩,
  ⟨4174065,4417867⟩,
  ⟨4173939,4417746⟩,
  ⟨4173812,4417626⟩,
  ⟨4173686,4417506⟩,
  ⟨4173559,4417386⟩,
  ⟨4173433,4417266⟩,
  ⟨4173306,4417145⟩,
  ⟨4173180,4417025⟩,
  ⟨4173053,4416905⟩,
  ⟨4172927,4416785⟩,
  ⟨4172801,4416665⟩,
  ⟨4172674,4416545⟩,
  ⟨4172548,4416425⟩,
  ⟨4172422,4416306⟩,
  ⟨4172296,4416186⟩,
  ⟨4172169,4416066⟩,
  ⟨4172043,4415946⟩,
  ⟨4171917,4415826⟩,
  ⟨4171791,4415706⟩,
  ⟨4171665,4415587⟩,
  ⟨4171539,4415467⟩
]

theorem screenA433200Block03584_03616 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03584 screenA433200Boundary03616 screenA433200Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 3584 screenA433200Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows03616_03648 : List CellEndpoint := [
  ⟨4171413,4415347⟩,
  ⟨4171287,4415228⟩,
  ⟨4171161,4415108⟩,
  ⟨4171035,4414989⟩,
  ⟨4170909,4414869⟩,
  ⟨4170784,4414750⟩,
  ⟨4170658,4414630⟩,
  ⟨4170532,4414511⟩,
  ⟨4170406,4414391⟩,
  ⟨4170280,4414272⟩,
  ⟨4170155,4414153⟩,
  ⟨4170029,4414033⟩,
  ⟨4169904,4413914⟩,
  ⟨4169778,4413795⟩,
  ⟨4169652,4413675⟩,
  ⟨4169527,4413556⟩,
  ⟨4169401,4413437⟩,
  ⟨4169276,4413318⟩,
  ⟨4169150,4413199⟩,
  ⟨4169025,4413080⟩,
  ⟨4168900,4412961⟩,
  ⟨4168774,4412842⟩,
  ⟨4168649,4412723⟩,
  ⟨4168524,4412604⟩,
  ⟨4168399,4412485⟩,
  ⟨4168273,4412366⟩,
  ⟨4168148,4412247⟩,
  ⟨4168023,4412128⟩,
  ⟨4167898,4412009⟩,
  ⟨4167773,4411890⟩,
  ⟨4167648,4411772⟩,
  ⟨4167523,4411653⟩
]

theorem screenA433200Block03616_03648 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03616 screenA433200Boundary03648 screenA433200Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 3616 screenA433200Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows03648_03680 : List CellEndpoint := [
  ⟨4167398,4411534⟩,
  ⟨4167273,4411416⟩,
  ⟨4167148,4411297⟩,
  ⟨4167023,4411178⟩,
  ⟨4166898,4411060⟩,
  ⟨4166773,4410941⟩,
  ⟨4166648,4410823⟩,
  ⟨4166524,4410704⟩,
  ⟨4166399,4410586⟩,
  ⟨4166274,4410467⟩,
  ⟨4166149,4410349⟩,
  ⟨4166025,4410231⟩,
  ⟨4165900,4410112⟩,
  ⟨4165776,4409994⟩,
  ⟨4165651,4409876⟩,
  ⟨4165526,4409757⟩,
  ⟨4165402,4409639⟩,
  ⟨4165277,4409521⟩,
  ⟨4165153,4409403⟩,
  ⟨4165029,4409285⟩,
  ⟨4164904,4409166⟩,
  ⟨4164780,4409048⟩,
  ⟨4164656,4408930⟩,
  ⟨4164531,4408812⟩,
  ⟨4164407,4408694⟩,
  ⟨4164283,4408576⟩,
  ⟨4164159,4408458⟩,
  ⟨4164034,4408341⟩,
  ⟨4163910,4408223⟩,
  ⟨4163786,4408105⟩,
  ⟨4163662,4407987⟩,
  ⟨4163538,4407869⟩
]

theorem screenA433200Block03648_03680 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03648 screenA433200Boundary03680 screenA433200Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 3648 screenA433200Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows03680_03712 : List CellEndpoint := [
  ⟨4163414,4407751⟩,
  ⟨4163290,4407634⟩,
  ⟨4163166,4407516⟩,
  ⟨4163042,4407398⟩,
  ⟨4162918,4407281⟩,
  ⟨4162794,4407163⟩,
  ⟨4162671,4407045⟩,
  ⟨4162547,4406928⟩,
  ⟨4162423,4406810⟩,
  ⟨4162299,4406693⟩,
  ⟨4162176,4406575⟩,
  ⟨4162052,4406458⟩,
  ⟨4161928,4406341⟩,
  ⟨4161805,4406223⟩,
  ⟨4161681,4406106⟩,
  ⟨4161557,4405989⟩,
  ⟨4161434,4405871⟩,
  ⟨4161310,4405754⟩,
  ⟨4161187,4405637⟩,
  ⟨4161063,4405519⟩,
  ⟨4160940,4405402⟩,
  ⟨4160817,4405285⟩,
  ⟨4160693,4405168⟩,
  ⟨4160570,4405051⟩,
  ⟨4160447,4404934⟩,
  ⟨4160323,4404817⟩,
  ⟨4160200,4404700⟩,
  ⟨4160077,4404583⟩,
  ⟨4159954,4404466⟩,
  ⟨4159831,4404349⟩,
  ⟨4159708,4404232⟩,
  ⟨4159584,4404115⟩
]

theorem screenA433200Block03680_03712 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03680 screenA433200Boundary03712 screenA433200Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 3680 screenA433200Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows03712_03744 : List CellEndpoint := [
  ⟨4159461,4403998⟩,
  ⟨4159338,4403882⟩,
  ⟨4159215,4403765⟩,
  ⟨4159092,4403648⟩,
  ⟨4158969,4403531⟩,
  ⟨4158847,4403415⟩,
  ⟨4158724,4403298⟩,
  ⟨4158601,4403181⟩,
  ⟨4158478,4403065⟩,
  ⟨4158355,4402948⟩,
  ⟨4158232,4402832⟩,
  ⟨4158110,4402715⟩,
  ⟨4157987,4402599⟩,
  ⟨4157864,4402482⟩,
  ⟨4157742,4402366⟩,
  ⟨4157619,4402249⟩,
  ⟨4157497,4402133⟩,
  ⟨4157374,4402017⟩,
  ⟨4157251,4401900⟩,
  ⟨4157129,4401784⟩,
  ⟨4157007,4401668⟩,
  ⟨4156884,4401551⟩,
  ⟨4156762,4401435⟩,
  ⟨4156639,4401319⟩,
  ⟨4156517,4401203⟩,
  ⟨4156395,4401087⟩,
  ⟨4156272,4400971⟩,
  ⟨4156150,4400855⟩,
  ⟨4156028,4400739⟩,
  ⟨4155906,4400623⟩,
  ⟨4155784,4400507⟩,
  ⟨4155661,4400391⟩
]

theorem screenA433200Block03712_03744 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03712 screenA433200Boundary03744 screenA433200Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 3712 screenA433200Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows03744_03776 : List CellEndpoint := [
  ⟨4155539,4400275⟩,
  ⟨4155417,4400159⟩,
  ⟨4155295,4400043⟩,
  ⟨4155173,4399927⟩,
  ⟨4155051,4399811⟩,
  ⟨4154929,4399695⟩,
  ⟨4154807,4399580⟩,
  ⟨4154685,4399464⟩,
  ⟨4154563,4399348⟩,
  ⟨4154442,4399233⟩,
  ⟨4154320,4399117⟩,
  ⟨4154198,4399001⟩,
  ⟨4154076,4398886⟩,
  ⟨4153955,4398770⟩,
  ⟨4153833,4398655⟩,
  ⟨4153711,4398539⟩,
  ⟨4153590,4398424⟩,
  ⟨4153468,4398308⟩,
  ⟨4153346,4398193⟩,
  ⟨4153225,4398077⟩,
  ⟨4153103,4397962⟩,
  ⟨4152982,4397847⟩,
  ⟨4152860,4397731⟩,
  ⟨4152739,4397616⟩,
  ⟨4152617,4397501⟩,
  ⟨4152496,4397386⟩,
  ⟨4152375,4397270⟩,
  ⟨4152253,4397155⟩,
  ⟨4152132,4397040⟩,
  ⟨4152011,4396925⟩,
  ⟨4151890,4396810⟩,
  ⟨4151768,4396695⟩
]

theorem screenA433200Block03744_03776 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03744 screenA433200Boundary03776 screenA433200Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 3744 screenA433200Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows03776_03808 : List CellEndpoint := [
  ⟨4151647,4396580⟩,
  ⟨4151526,4396465⟩,
  ⟨4151405,4396350⟩,
  ⟨4151284,4396235⟩,
  ⟨4151163,4396120⟩,
  ⟨4151042,4396005⟩,
  ⟨4150921,4395890⟩,
  ⟨4150800,4395775⟩,
  ⟨4150679,4395661⟩,
  ⟨4150558,4395546⟩,
  ⟨4150437,4395431⟩,
  ⟨4150316,4395316⟩,
  ⟨4150195,4395202⟩,
  ⟨4150075,4395087⟩,
  ⟨4149954,4394972⟩,
  ⟨4149833,4394858⟩,
  ⟨4149712,4394743⟩,
  ⟨4149592,4394628⟩,
  ⟨4149471,4394514⟩,
  ⟨4149350,4394399⟩,
  ⟨4149230,4394285⟩,
  ⟨4149109,4394171⟩,
  ⟨4148989,4394056⟩,
  ⟨4148868,4393942⟩,
  ⟨4148748,4393827⟩,
  ⟨4148627,4393713⟩,
  ⟨4148507,4393599⟩,
  ⟨4148386,4393484⟩,
  ⟨4148266,4393370⟩,
  ⟨4148146,4393256⟩,
  ⟨4148025,4393142⟩,
  ⟨4147905,4393027⟩
]

theorem screenA433200Block03776_03808 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03776 screenA433200Boundary03808 screenA433200Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 3776 screenA433200Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows03808_03840 : List CellEndpoint := [
  ⟨4147785,4392913⟩,
  ⟨4147665,4392799⟩,
  ⟨4147544,4392685⟩,
  ⟨4147424,4392571⟩,
  ⟨4147304,4392457⟩,
  ⟨4147184,4392343⟩,
  ⟨4147064,4392229⟩,
  ⟨4146944,4392115⟩,
  ⟨4146824,4392001⟩,
  ⟨4146704,4391887⟩,
  ⟨4146584,4391773⟩,
  ⟨4146464,4391659⟩,
  ⟨4146344,4391546⟩,
  ⟨4146224,4391432⟩,
  ⟨4146104,4391318⟩,
  ⟨4145984,4391204⟩,
  ⟨4145864,4391091⟩,
  ⟨4145745,4390977⟩,
  ⟨4145625,4390863⟩,
  ⟨4145505,4390750⟩,
  ⟨4145385,4390636⟩,
  ⟨4145266,4390522⟩,
  ⟨4145146,4390409⟩,
  ⟨4145027,4390295⟩,
  ⟨4144907,4390182⟩,
  ⟨4144787,4390068⟩,
  ⟨4144668,4389955⟩,
  ⟨4144548,4389841⟩,
  ⟨4144429,4389728⟩,
  ⟨4144310,4389615⟩,
  ⟨4144190,4389501⟩,
  ⟨4144071,4389388⟩
]

theorem screenA433200Block03808_03840 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03808 screenA433200Boundary03840 screenA433200Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 3808 screenA433200Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows03840_03872 : List CellEndpoint := [
  ⟨4143951,4389275⟩,
  ⟨4143832,4389161⟩,
  ⟨4143713,4389048⟩,
  ⟨4143593,4388935⟩,
  ⟨4143474,4388822⟩,
  ⟨4143355,4388709⟩,
  ⟨4143236,4388596⟩,
  ⟨4143117,4388482⟩,
  ⟨4142997,4388369⟩,
  ⟨4142878,4388256⟩,
  ⟨4142759,4388143⟩,
  ⟨4142640,4388030⟩,
  ⟨4142521,4387917⟩,
  ⟨4142402,4387804⟩,
  ⟨4142283,4387692⟩,
  ⟨4142164,4387579⟩,
  ⟨4142045,4387466⟩,
  ⟨4141927,4387353⟩,
  ⟨4141808,4387240⟩,
  ⟨4141689,4387127⟩,
  ⟨4141570,4387015⟩,
  ⟨4141451,4386902⟩,
  ⟨4141333,4386789⟩,
  ⟨4141214,4386676⟩,
  ⟨4141095,4386564⟩,
  ⟨4140976,4386451⟩,
  ⟨4140858,4386339⟩,
  ⟨4140739,4386226⟩,
  ⟨4140621,4386114⟩,
  ⟨4140502,4386001⟩,
  ⟨4140384,4385889⟩,
  ⟨4140265,4385776⟩
]

theorem screenA433200Block03840_03872 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03840 screenA433200Boundary03872 screenA433200Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 3840 screenA433200Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows03872_03904 : List CellEndpoint := [
  ⟨4140147,4385664⟩,
  ⟨4140028,4385551⟩,
  ⟨4139910,4385439⟩,
  ⟨4139791,4385326⟩,
  ⟨4139673,4385214⟩,
  ⟨4139555,4385102⟩,
  ⟨4139436,4384990⟩,
  ⟨4139318,4384877⟩,
  ⟨4139200,4384765⟩,
  ⟨4139082,4384653⟩,
  ⟨4138963,4384541⟩,
  ⟨4138845,4384429⟩,
  ⟨4138727,4384316⟩,
  ⟨4138609,4384204⟩,
  ⟨4138491,4384092⟩,
  ⟨4138373,4383980⟩,
  ⟨4138255,4383868⟩,
  ⟨4138137,4383756⟩,
  ⟨4138019,4383644⟩,
  ⟨4137901,4383532⟩,
  ⟨4137783,4383420⟩,
  ⟨4137665,4383309⟩,
  ⟨4137547,4383197⟩,
  ⟨4137429,4383085⟩,
  ⟨4137311,4382973⟩,
  ⟨4137194,4382861⟩,
  ⟨4137076,4382749⟩,
  ⟨4136958,4382638⟩,
  ⟨4136840,4382526⟩,
  ⟨4136723,4382414⟩,
  ⟨4136605,4382303⟩,
  ⟨4136488,4382191⟩
]

theorem screenA433200Block03872_03904 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03872 screenA433200Boundary03904 screenA433200Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 3872 screenA433200Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows03904_03936 : List CellEndpoint := [
  ⟨4136370,4382080⟩,
  ⟨4136252,4381968⟩,
  ⟨4136135,4381856⟩,
  ⟨4136017,4381745⟩,
  ⟨4135900,4381633⟩,
  ⟨4135782,4381522⟩,
  ⟨4135665,4381410⟩,
  ⟨4135548,4381299⟩,
  ⟨4135430,4381188⟩,
  ⟨4135313,4381076⟩,
  ⟨4135195,4380965⟩,
  ⟨4135078,4380854⟩,
  ⟨4134961,4380742⟩,
  ⟨4134844,4380631⟩,
  ⟨4134726,4380520⟩,
  ⟨4134609,4380409⟩,
  ⟨4134492,4380297⟩,
  ⟨4134375,4380186⟩,
  ⟨4134258,4380075⟩,
  ⟨4134141,4379964⟩,
  ⟨4134024,4379853⟩,
  ⟨4133907,4379742⟩,
  ⟨4133790,4379631⟩,
  ⟨4133673,4379520⟩,
  ⟨4133556,4379409⟩,
  ⟨4133439,4379298⟩,
  ⟨4133322,4379187⟩,
  ⟨4133205,4379076⟩,
  ⟨4133088,4378965⟩,
  ⟨4132971,4378854⟩,
  ⟨4132855,4378744⟩,
  ⟨4132738,4378633⟩
]

theorem screenA433200Block03904_03936 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03904 screenA433200Boundary03936 screenA433200Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 3904 screenA433200Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows03936_03968 : List CellEndpoint := [
  ⟨4132621,4378522⟩,
  ⟨4132504,4378411⟩,
  ⟨4132388,4378301⟩,
  ⟨4132271,4378190⟩,
  ⟨4132154,4378079⟩,
  ⟨4132038,4377969⟩,
  ⟨4131921,4377858⟩,
  ⟨4131805,4377747⟩,
  ⟨4131688,4377637⟩,
  ⟨4131572,4377526⟩,
  ⟨4131455,4377416⟩,
  ⟨4131339,4377305⟩,
  ⟨4131222,4377195⟩,
  ⟨4131106,4377084⟩,
  ⟨4130990,4376974⟩,
  ⟨4130873,4376863⟩,
  ⟨4130757,4376753⟩,
  ⟨4130641,4376643⟩,
  ⟨4130524,4376532⟩,
  ⟨4130408,4376422⟩,
  ⟨4130292,4376312⟩,
  ⟨4130176,4376202⟩,
  ⟨4130060,4376091⟩,
  ⟨4129943,4375981⟩,
  ⟨4129827,4375871⟩,
  ⟨4129711,4375761⟩,
  ⟨4129595,4375651⟩,
  ⟨4129479,4375541⟩,
  ⟨4129363,4375431⟩,
  ⟨4129247,4375321⟩,
  ⟨4129131,4375211⟩,
  ⟨4129015,4375101⟩
]

theorem screenA433200Block03936_03968 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03936 screenA433200Boundary03968 screenA433200Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 3936 screenA433200Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows03968_04000 : List CellEndpoint := [
  ⟨4128899,4374991⟩,
  ⟨4128784,4374881⟩,
  ⟨4128668,4374771⟩,
  ⟨4128552,4374661⟩,
  ⟨4128436,4374551⟩,
  ⟨4128320,4374441⟩,
  ⟨4128205,4374331⟩,
  ⟨4128089,4374222⟩,
  ⟨4127973,4374112⟩,
  ⟨4127858,4374002⟩,
  ⟨4127742,4373892⟩,
  ⟨4127626,4373783⟩,
  ⟨4127511,4373673⟩,
  ⟨4127395,4373564⟩,
  ⟨4127280,4373454⟩,
  ⟨4127164,4373344⟩,
  ⟨4127049,4373235⟩,
  ⟨4126933,4373125⟩,
  ⟨4126818,4373016⟩,
  ⟨4126702,4372906⟩,
  ⟨4126587,4372797⟩,
  ⟨4126472,4372687⟩,
  ⟨4126356,4372578⟩,
  ⟨4126241,4372469⟩,
  ⟨4126126,4372359⟩,
  ⟨4126011,4372250⟩,
  ⟨4125895,4372141⟩,
  ⟨4125780,4372031⟩,
  ⟨4125665,4371922⟩,
  ⟨4125550,4371813⟩,
  ⟨4125435,4371704⟩,
  ⟨4125320,4371594⟩
]

theorem screenA433200Block03968_04000 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03968 screenA433200Boundary04000 screenA433200Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 3968 screenA433200Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows04000_04032 : List CellEndpoint := [
  ⟨4125205,4371485⟩,
  ⟨4125090,4371376⟩,
  ⟨4124975,4371267⟩,
  ⟨4124860,4371158⟩,
  ⟨4124745,4371049⟩,
  ⟨4124630,4370940⟩,
  ⟨4124515,4370831⟩,
  ⟨4124400,4370722⟩,
  ⟨4124285,4370613⟩,
  ⟨4124170,4370504⟩,
  ⟨4124056,4370395⟩,
  ⟨4123941,4370286⟩,
  ⟨4123826,4370177⟩,
  ⟨4123711,4370068⟩,
  ⟨4123597,4369960⟩,
  ⟨4123482,4369851⟩,
  ⟨4123367,4369742⟩,
  ⟨4123253,4369633⟩,
  ⟨4123138,4369525⟩,
  ⟨4123024,4369416⟩,
  ⟨4122909,4369307⟩,
  ⟨4122794,4369199⟩,
  ⟨4122680,4369090⟩,
  ⟨4122566,4368981⟩,
  ⟨4122451,4368873⟩,
  ⟨4122337,4368764⟩,
  ⟨4122222,4368656⟩,
  ⟨4122108,4368547⟩,
  ⟨4121994,4368439⟩,
  ⟨4121879,4368330⟩,
  ⟨4121765,4368222⟩,
  ⟨4121651,4368113⟩
]

theorem screenA433200Block04000_04032 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04000 screenA433200Boundary04032 screenA433200Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 4000 screenA433200Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows04032_04064 : List CellEndpoint := [
  ⟨4121536,4368005⟩,
  ⟨4121422,4367897⟩,
  ⟨4121308,4367788⟩,
  ⟨4121194,4367680⟩,
  ⟨4121080,4367572⟩,
  ⟨4120966,4367464⟩,
  ⟨4120852,4367355⟩,
  ⟨4120738,4367247⟩,
  ⟨4120623,4367139⟩,
  ⟨4120509,4367031⟩,
  ⟨4120395,4366923⟩,
  ⟨4120282,4366815⟩,
  ⟨4120168,4366706⟩,
  ⟨4120054,4366598⟩,
  ⟨4119940,4366490⟩,
  ⟨4119826,4366382⟩,
  ⟨4119712,4366274⟩,
  ⟨4119598,4366166⟩,
  ⟨4119485,4366059⟩,
  ⟨4119371,4365951⟩,
  ⟨4119257,4365843⟩,
  ⟨4119143,4365735⟩,
  ⟨4119030,4365627⟩,
  ⟨4118916,4365519⟩,
  ⟨4118802,4365411⟩,
  ⟨4118689,4365304⟩,
  ⟨4118575,4365196⟩,
  ⟨4118462,4365088⟩,
  ⟨4118348,4364980⟩,
  ⟨4118235,4364873⟩,
  ⟨4118121,4364765⟩,
  ⟨4118008,4364658⟩
]

theorem screenA433200Block04032_04064 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04032 screenA433200Boundary04064 screenA433200Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 4032 screenA433200Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows04064_04096 : List CellEndpoint := [
  ⟨4117894,4364550⟩,
  ⟨4117781,4364442⟩,
  ⟨4117667,4364335⟩,
  ⟨4117554,4364227⟩,
  ⟨4117441,4364120⟩,
  ⟨4117327,4364012⟩,
  ⟨4117214,4363905⟩,
  ⟨4117101,4363797⟩,
  ⟨4116988,4363690⟩,
  ⟨4116875,4363583⟩,
  ⟨4116761,4363475⟩,
  ⟨4116648,4363368⟩,
  ⟨4116535,4363261⟩,
  ⟨4116422,4363153⟩,
  ⟨4116309,4363046⟩,
  ⟨4116196,4362939⟩,
  ⟨4116083,4362832⟩,
  ⟨4115970,4362724⟩,
  ⟨4115857,4362617⟩,
  ⟨4115744,4362510⟩,
  ⟨4115631,4362403⟩,
  ⟨4115518,4362296⟩,
  ⟨4115405,4362189⟩,
  ⟨4115292,4362082⟩,
  ⟨4115179,4361975⟩,
  ⟨4115067,4361868⟩,
  ⟨4114954,4361761⟩,
  ⟨4114841,4361654⟩,
  ⟨4114728,4361547⟩,
  ⟨4114616,4361440⟩,
  ⟨4114503,4361333⟩,
  ⟨4114390,4361226⟩
]

theorem screenA433200Block04064_04096 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04064 screenA433200Boundary04096 screenA433200Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 4064 screenA433200Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows03584_03648 : List CellEndpoint := screenA433200Rows03584_03616++screenA433200Rows03616_03648
theorem screenA433200Block03584_03648 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03584 screenA433200Boundary03648 screenA433200Rows03584_03648 :=
  screenA433200Block03584_03616.append screenA433200Block03616_03648

def screenA433200Rows03648_03712 : List CellEndpoint := screenA433200Rows03648_03680++screenA433200Rows03680_03712
theorem screenA433200Block03648_03712 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03648 screenA433200Boundary03712 screenA433200Rows03648_03712 :=
  screenA433200Block03648_03680.append screenA433200Block03680_03712

def screenA433200Rows03584_03712 : List CellEndpoint := screenA433200Rows03584_03648++screenA433200Rows03648_03712
theorem screenA433200Block03584_03712 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03584 screenA433200Boundary03712 screenA433200Rows03584_03712 :=
  screenA433200Block03584_03648.append screenA433200Block03648_03712

def screenA433200Rows03712_03776 : List CellEndpoint := screenA433200Rows03712_03744++screenA433200Rows03744_03776
theorem screenA433200Block03712_03776 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03712 screenA433200Boundary03776 screenA433200Rows03712_03776 :=
  screenA433200Block03712_03744.append screenA433200Block03744_03776

def screenA433200Rows03776_03840 : List CellEndpoint := screenA433200Rows03776_03808++screenA433200Rows03808_03840
theorem screenA433200Block03776_03840 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03776 screenA433200Boundary03840 screenA433200Rows03776_03840 :=
  screenA433200Block03776_03808.append screenA433200Block03808_03840

def screenA433200Rows03712_03840 : List CellEndpoint := screenA433200Rows03712_03776++screenA433200Rows03776_03840
theorem screenA433200Block03712_03840 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03712 screenA433200Boundary03840 screenA433200Rows03712_03840 :=
  screenA433200Block03712_03776.append screenA433200Block03776_03840

def screenA433200Rows03584_03840 : List CellEndpoint := screenA433200Rows03584_03712++screenA433200Rows03712_03840
theorem screenA433200Block03584_03840 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03584 screenA433200Boundary03840 screenA433200Rows03584_03840 :=
  screenA433200Block03584_03712.append screenA433200Block03712_03840

def screenA433200Rows03840_03904 : List CellEndpoint := screenA433200Rows03840_03872++screenA433200Rows03872_03904
theorem screenA433200Block03840_03904 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03840 screenA433200Boundary03904 screenA433200Rows03840_03904 :=
  screenA433200Block03840_03872.append screenA433200Block03872_03904

def screenA433200Rows03904_03968 : List CellEndpoint := screenA433200Rows03904_03936++screenA433200Rows03936_03968
theorem screenA433200Block03904_03968 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03904 screenA433200Boundary03968 screenA433200Rows03904_03968 :=
  screenA433200Block03904_03936.append screenA433200Block03936_03968

def screenA433200Rows03840_03968 : List CellEndpoint := screenA433200Rows03840_03904++screenA433200Rows03904_03968
theorem screenA433200Block03840_03968 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03840 screenA433200Boundary03968 screenA433200Rows03840_03968 :=
  screenA433200Block03840_03904.append screenA433200Block03904_03968

def screenA433200Rows03968_04032 : List CellEndpoint := screenA433200Rows03968_04000++screenA433200Rows04000_04032
theorem screenA433200Block03968_04032 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03968 screenA433200Boundary04032 screenA433200Rows03968_04032 :=
  screenA433200Block03968_04000.append screenA433200Block04000_04032

def screenA433200Rows04032_04096 : List CellEndpoint := screenA433200Rows04032_04064++screenA433200Rows04064_04096
theorem screenA433200Block04032_04096 : GridCertificateBlock screenA433200Parameters screenA433200Boundary04032 screenA433200Boundary04096 screenA433200Rows04032_04096 :=
  screenA433200Block04032_04064.append screenA433200Block04064_04096

def screenA433200Rows03968_04096 : List CellEndpoint := screenA433200Rows03968_04032++screenA433200Rows04032_04096
theorem screenA433200Block03968_04096 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03968 screenA433200Boundary04096 screenA433200Rows03968_04096 :=
  screenA433200Block03968_04032.append screenA433200Block04032_04096

def screenA433200Rows03840_04096 : List CellEndpoint := screenA433200Rows03840_03968++screenA433200Rows03968_04096
theorem screenA433200Block03840_04096 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03840 screenA433200Boundary04096 screenA433200Rows03840_04096 :=
  screenA433200Block03840_03968.append screenA433200Block03968_04096

def screenA433200Rows03584_04096 : List CellEndpoint := screenA433200Rows03584_03840++screenA433200Rows03840_04096
theorem screenA433200Block03584_04096 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03584 screenA433200Boundary04096 screenA433200Rows03584_04096 :=
  screenA433200Block03584_03840.append screenA433200Block03840_04096

end V8.RealModel.ScreenGrid
