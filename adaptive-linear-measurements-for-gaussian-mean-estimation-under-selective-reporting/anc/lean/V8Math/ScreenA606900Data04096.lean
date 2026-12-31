import V8Math.ScreenA606900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA606900Rows04096_04128 : List CellEndpoint := [
  ⟨4194465,4437225⟩,
  ⟨4194354,4437120⟩,
  ⟨4194244,4437015⟩,
  ⟨4194133,4436910⟩,
  ⟨4194023,4436805⟩,
  ⟨4193912,4436700⟩,
  ⟨4193802,4436595⟩,
  ⟨4193691,4436490⟩,
  ⟨4193581,4436385⟩,
  ⟨4193470,4436280⟩,
  ⟨4193360,4436175⟩,
  ⟨4193249,4436070⟩,
  ⟨4193139,4435965⟩,
  ⟨4193029,4435861⟩,
  ⟨4192918,4435756⟩,
  ⟨4192808,4435651⟩,
  ⟨4192698,4435546⟩,
  ⟨4192587,4435441⟩,
  ⟨4192477,4435337⟩,
  ⟨4192367,4435232⟩,
  ⟨4192257,4435127⟩,
  ⟨4192147,4435023⟩,
  ⟨4192036,4434918⟩,
  ⟨4191926,4434813⟩,
  ⟨4191816,4434709⟩,
  ⟨4191706,4434604⟩,
  ⟨4191596,4434500⟩,
  ⟨4191486,4434395⟩,
  ⟨4191376,4434291⟩,
  ⟨4191266,4434186⟩,
  ⟨4191156,4434082⟩,
  ⟨4191046,4433977⟩
]

theorem screenA606900Block04096_04128 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04096 screenA606900Boundary04128 screenA606900Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 4096 screenA606900Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows04128_04160 : List CellEndpoint := [
  ⟨4190936,4433873⟩,
  ⟨4190826,4433768⟩,
  ⟨4190717,4433664⟩,
  ⟨4190607,4433560⟩,
  ⟨4190497,4433455⟩,
  ⟨4190387,4433351⟩,
  ⟨4190277,4433247⟩,
  ⟨4190168,4433143⟩,
  ⟨4190058,4433038⟩,
  ⟨4189948,4432934⟩,
  ⟨4189839,4432830⟩,
  ⟨4189729,4432726⟩,
  ⟨4189619,4432622⟩,
  ⟨4189510,4432518⟩,
  ⟨4189400,4432413⟩,
  ⟨4189291,4432309⟩,
  ⟨4189181,4432205⟩,
  ⟨4189072,4432101⟩,
  ⟨4188962,4431997⟩,
  ⟨4188853,4431893⟩,
  ⟨4188743,4431789⟩,
  ⟨4188634,4431685⟩,
  ⟨4188525,4431582⟩,
  ⟨4188415,4431478⟩,
  ⟨4188306,4431374⟩,
  ⟨4188197,4431270⟩,
  ⟨4188087,4431166⟩,
  ⟨4187978,4431062⟩,
  ⟨4187869,4430959⟩,
  ⟨4187760,4430855⟩,
  ⟨4187650,4430751⟩,
  ⟨4187541,4430647⟩
]

theorem screenA606900Block04128_04160 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04128 screenA606900Boundary04160 screenA606900Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 4128 screenA606900Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows04160_04192 : List CellEndpoint := [
  ⟨4187432,4430544⟩,
  ⟨4187323,4430440⟩,
  ⟨4187214,4430336⟩,
  ⟨4187105,4430233⟩,
  ⟨4186996,4430129⟩,
  ⟨4186887,4430026⟩,
  ⟨4186778,4429922⟩,
  ⟨4186669,4429819⟩,
  ⟨4186560,4429715⟩,
  ⟨4186451,4429612⟩,
  ⟨4186342,4429508⟩,
  ⟨4186233,4429405⟩,
  ⟨4186124,4429301⟩,
  ⟨4186015,4429198⟩,
  ⟨4185907,4429095⟩,
  ⟨4185798,4428991⟩,
  ⟨4185689,4428888⟩,
  ⟨4185580,4428785⟩,
  ⟨4185472,4428681⟩,
  ⟨4185363,4428578⟩,
  ⟨4185254,4428475⟩,
  ⟨4185146,4428372⟩,
  ⟨4185037,4428269⟩,
  ⟨4184928,4428165⟩,
  ⟨4184820,4428062⟩,
  ⟨4184711,4427959⟩,
  ⟨4184603,4427856⟩,
  ⟨4184494,4427753⟩,
  ⟨4184386,4427650⟩,
  ⟨4184277,4427547⟩,
  ⟨4184169,4427444⟩,
  ⟨4184060,4427341⟩
]

theorem screenA606900Block04160_04192 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04160 screenA606900Boundary04192 screenA606900Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 4160 screenA606900Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows04192_04224 : List CellEndpoint := [
  ⟨4183952,4427238⟩,
  ⟨4183844,4427135⟩,
  ⟨4183735,4427032⟩,
  ⟨4183627,4426929⟩,
  ⟨4183519,4426826⟩,
  ⟨4183411,4426724⟩,
  ⟨4183302,4426621⟩,
  ⟨4183194,4426518⟩,
  ⟨4183086,4426415⟩,
  ⟨4182978,4426312⟩,
  ⟨4182870,4426210⟩,
  ⟨4182761,4426107⟩,
  ⟨4182653,4426004⟩,
  ⟨4182545,4425902⟩,
  ⟨4182437,4425799⟩,
  ⟨4182329,4425696⟩,
  ⟨4182221,4425594⟩,
  ⟨4182113,4425491⟩,
  ⟨4182005,4425389⟩,
  ⟨4181897,4425286⟩,
  ⟨4181789,4425183⟩,
  ⟨4181681,4425081⟩,
  ⟨4181573,4424979⟩,
  ⟨4181466,4424876⟩,
  ⟨4181358,4424774⟩,
  ⟨4181250,4424671⟩,
  ⟨4181142,4424569⟩,
  ⟨4181034,4424467⟩,
  ⟨4180927,4424364⟩,
  ⟨4180819,4424262⟩,
  ⟨4180711,4424160⟩,
  ⟨4180604,4424057⟩
]

theorem screenA606900Block04192_04224 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04192 screenA606900Boundary04224 screenA606900Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 4192 screenA606900Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows04224_04256 : List CellEndpoint := [
  ⟨4180496,4423955⟩,
  ⟨4180388,4423853⟩,
  ⟨4180281,4423751⟩,
  ⟨4180173,4423648⟩,
  ⟨4180066,4423546⟩,
  ⟨4179958,4423444⟩,
  ⟨4179851,4423342⟩,
  ⟨4179743,4423240⟩,
  ⟨4179636,4423138⟩,
  ⟨4179528,4423036⟩,
  ⟨4179421,4422934⟩,
  ⟨4179313,4422832⟩,
  ⟨4179206,4422730⟩,
  ⟨4179099,4422628⟩,
  ⟨4178991,4422526⟩,
  ⟨4178884,4422424⟩,
  ⟨4178777,4422322⟩,
  ⟨4178669,4422220⟩,
  ⟨4178562,4422118⟩,
  ⟨4178455,4422017⟩,
  ⟨4178348,4421915⟩,
  ⟨4178241,4421813⟩,
  ⟨4178133,4421711⟩,
  ⟨4178026,4421609⟩,
  ⟨4177919,4421508⟩,
  ⟨4177812,4421406⟩,
  ⟨4177705,4421304⟩,
  ⟨4177598,4421203⟩,
  ⟨4177491,4421101⟩,
  ⟨4177384,4420999⟩,
  ⟨4177277,4420898⟩,
  ⟨4177170,4420796⟩
]

theorem screenA606900Block04224_04256 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04224 screenA606900Boundary04256 screenA606900Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 4224 screenA606900Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows04256_04288 : List CellEndpoint := [
  ⟨4177063,4420695⟩,
  ⟨4176956,4420593⟩,
  ⟨4176850,4420492⟩,
  ⟨4176743,4420390⟩,
  ⟨4176636,4420289⟩,
  ⟨4176529,4420187⟩,
  ⟨4176422,4420086⟩,
  ⟨4176316,4419984⟩,
  ⟨4176209,4419883⟩,
  ⟨4176102,4419782⟩,
  ⟨4175995,4419680⟩,
  ⟨4175889,4419579⟩,
  ⟨4175782,4419478⟩,
  ⟨4175675,4419377⟩,
  ⟨4175569,4419275⟩,
  ⟨4175462,4419174⟩,
  ⟨4175356,4419073⟩,
  ⟨4175249,4418972⟩,
  ⟨4175143,4418871⟩,
  ⟨4175036,4418769⟩,
  ⟨4174930,4418668⟩,
  ⟨4174823,4418567⟩,
  ⟨4174717,4418466⟩,
  ⟨4174610,4418365⟩,
  ⟨4174504,4418264⟩,
  ⟨4174398,4418163⟩,
  ⟨4174291,4418062⟩,
  ⟨4174185,4417961⟩,
  ⟨4174079,4417860⟩,
  ⟨4173972,4417759⟩,
  ⟨4173866,4417658⟩,
  ⟨4173760,4417557⟩
]

theorem screenA606900Block04256_04288 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04256 screenA606900Boundary04288 screenA606900Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 4256 screenA606900Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows04288_04320 : List CellEndpoint := [
  ⟨4173654,4417457⟩,
  ⟨4173548,4417356⟩,
  ⟨4173441,4417255⟩,
  ⟨4173335,4417154⟩,
  ⟨4173229,4417053⟩,
  ⟨4173123,4416953⟩,
  ⟨4173017,4416852⟩,
  ⟨4172911,4416751⟩,
  ⟨4172805,4416651⟩,
  ⟨4172699,4416550⟩,
  ⟨4172593,4416449⟩,
  ⟨4172487,4416349⟩,
  ⟨4172381,4416248⟩,
  ⟨4172275,4416147⟩,
  ⟨4172169,4416047⟩,
  ⟨4172063,4415946⟩,
  ⟨4171958,4415846⟩,
  ⟨4171852,4415745⟩,
  ⟨4171746,4415645⟩,
  ⟨4171640,4415544⟩,
  ⟨4171534,4415444⟩,
  ⟨4171429,4415344⟩,
  ⟨4171323,4415243⟩,
  ⟨4171217,4415143⟩,
  ⟨4171112,4415042⟩,
  ⟨4171006,4414942⟩,
  ⟨4170900,4414842⟩,
  ⟨4170795,4414742⟩,
  ⟨4170689,4414641⟩,
  ⟨4170584,4414541⟩,
  ⟨4170478,4414441⟩,
  ⟨4170373,4414341⟩
]

theorem screenA606900Block04288_04320 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04288 screenA606900Boundary04320 screenA606900Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 4288 screenA606900Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows04320_04352 : List CellEndpoint := [
  ⟨4170267,4414240⟩,
  ⟨4170162,4414140⟩,
  ⟨4170056,4414040⟩,
  ⟨4169951,4413940⟩,
  ⟨4169845,4413840⟩,
  ⟨4169740,4413740⟩,
  ⟨4169635,4413640⟩,
  ⟨4169529,4413540⟩,
  ⟨4169424,4413440⟩,
  ⟨4169319,4413340⟩,
  ⟨4169213,4413240⟩,
  ⟨4169108,4413140⟩,
  ⟨4169003,4413040⟩,
  ⟨4168898,4412940⟩,
  ⟨4168793,4412840⟩,
  ⟨4168687,4412740⟩,
  ⟨4168582,4412640⟩,
  ⟨4168477,4412541⟩,
  ⟨4168372,4412441⟩,
  ⟨4168267,4412341⟩,
  ⟨4168162,4412241⟩,
  ⟨4168057,4412142⟩,
  ⟨4167952,4412042⟩,
  ⟨4167847,4411942⟩,
  ⟨4167742,4411842⟩,
  ⟨4167637,4411743⟩,
  ⟨4167532,4411643⟩,
  ⟨4167427,4411544⟩,
  ⟨4167322,4411444⟩,
  ⟨4167217,4411344⟩,
  ⟨4167113,4411245⟩,
  ⟨4167008,4411145⟩
]

theorem screenA606900Block04320_04352 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04320 screenA606900Boundary04352 screenA606900Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 4320 screenA606900Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows04352_04384 : List CellEndpoint := [
  ⟨4166903,4411046⟩,
  ⟨4166798,4410946⟩,
  ⟨4166694,4410847⟩,
  ⟨4166589,4410747⟩,
  ⟨4166484,4410648⟩,
  ⟨4166379,4410549⟩,
  ⟨4166275,4410449⟩,
  ⟨4166170,4410350⟩,
  ⟨4166065,4410251⟩,
  ⟨4165961,4410151⟩,
  ⟨4165856,4410052⟩,
  ⟨4165752,4409953⟩,
  ⟨4165647,4409853⟩,
  ⟨4165543,4409754⟩,
  ⟨4165438,4409655⟩,
  ⟨4165334,4409556⟩,
  ⟨4165229,4409457⟩,
  ⟨4165125,4409357⟩,
  ⟨4165020,4409258⟩,
  ⟨4164916,4409159⟩,
  ⟨4164812,4409060⟩,
  ⟨4164707,4408961⟩,
  ⟨4164603,4408862⟩,
  ⟨4164499,4408763⟩,
  ⟨4164394,4408664⟩,
  ⟨4164290,4408565⟩,
  ⟨4164186,4408466⟩,
  ⟨4164082,4408367⟩,
  ⟨4163978,4408268⟩,
  ⟨4163873,4408169⟩,
  ⟨4163769,4408070⟩,
  ⟨4163665,4407971⟩
]

theorem screenA606900Block04352_04384 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04352 screenA606900Boundary04384 screenA606900Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 4352 screenA606900Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows04384_04416 : List CellEndpoint := [
  ⟨4163561,4407873⟩,
  ⟨4163457,4407774⟩,
  ⟨4163353,4407675⟩,
  ⟨4163249,4407576⟩,
  ⟨4163145,4407477⟩,
  ⟨4163041,4407379⟩,
  ⟨4162937,4407280⟩,
  ⟨4162833,4407181⟩,
  ⟨4162729,4407083⟩,
  ⟨4162625,4406984⟩,
  ⟨4162521,4406885⟩,
  ⟨4162417,4406787⟩,
  ⟨4162314,4406688⟩,
  ⟨4162210,4406589⟩,
  ⟨4162106,4406491⟩,
  ⟨4162002,4406392⟩,
  ⟨4161898,4406294⟩,
  ⟨4161795,4406195⟩,
  ⟨4161691,4406097⟩,
  ⟨4161587,4405998⟩,
  ⟨4161483,4405900⟩,
  ⟨4161380,4405802⟩,
  ⟨4161276,4405703⟩,
  ⟨4161173,4405605⟩,
  ⟨4161069,4405506⟩,
  ⟨4160965,4405408⟩,
  ⟨4160862,4405310⟩,
  ⟨4160758,4405211⟩,
  ⟨4160655,4405113⟩,
  ⟨4160551,4405015⟩,
  ⟨4160448,4404917⟩,
  ⟨4160344,4404819⟩
]

theorem screenA606900Block04384_04416 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04384 screenA606900Boundary04416 screenA606900Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 4384 screenA606900Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows04416_04448 : List CellEndpoint := [
  ⟨4160241,4404720⟩,
  ⟨4160138,4404622⟩,
  ⟨4160034,4404524⟩,
  ⟨4159931,4404426⟩,
  ⟨4159828,4404328⟩,
  ⟨4159724,4404230⟩,
  ⟨4159621,4404132⟩,
  ⟨4159518,4404034⟩,
  ⟨4159414,4403936⟩,
  ⟨4159311,4403837⟩,
  ⟨4159208,4403740⟩,
  ⟨4159105,4403642⟩,
  ⟨4159002,4403544⟩,
  ⟨4158898,4403446⟩,
  ⟨4158795,4403348⟩,
  ⟨4158692,4403250⟩,
  ⟨4158589,4403152⟩,
  ⟨4158486,4403054⟩,
  ⟨4158383,4402956⟩,
  ⟨4158280,4402858⟩,
  ⟨4158177,4402761⟩,
  ⟨4158074,4402663⟩,
  ⟨4157971,4402565⟩,
  ⟨4157868,4402467⟩,
  ⟨4157765,4402370⟩,
  ⟨4157662,4402272⟩,
  ⟨4157559,4402174⟩,
  ⟨4157457,4402077⟩,
  ⟨4157354,4401979⟩,
  ⟨4157251,4401881⟩,
  ⟨4157148,4401784⟩,
  ⟨4157045,4401686⟩
]

theorem screenA606900Block04416_04448 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04416 screenA606900Boundary04448 screenA606900Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 4416 screenA606900Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows04448_04480 : List CellEndpoint := [
  ⟨4156943,4401589⟩,
  ⟨4156840,4401491⟩,
  ⟨4156737,4401394⟩,
  ⟨4156634,4401296⟩,
  ⟨4156532,4401199⟩,
  ⟨4156429,4401101⟩,
  ⟨4156326,4401004⟩,
  ⟨4156224,4400906⟩,
  ⟨4156121,4400809⟩,
  ⟨4156019,4400712⟩,
  ⟨4155916,4400614⟩,
  ⟨4155814,4400517⟩,
  ⟨4155711,4400420⟩,
  ⟨4155609,4400322⟩,
  ⟨4155506,4400225⟩,
  ⟨4155404,4400128⟩,
  ⟨4155301,4400031⟩,
  ⟨4155199,4399933⟩,
  ⟨4155097,4399836⟩,
  ⟨4154994,4399739⟩,
  ⟨4154892,4399642⟩,
  ⟨4154789,4399545⟩,
  ⟨4154687,4399448⟩,
  ⟨4154585,4399351⟩,
  ⟨4154483,4399254⟩,
  ⟨4154380,4399156⟩,
  ⟨4154278,4399059⟩,
  ⟨4154176,4398962⟩,
  ⟨4154074,4398865⟩,
  ⟨4153972,4398768⟩,
  ⟨4153870,4398672⟩,
  ⟨4153767,4398575⟩
]

theorem screenA606900Block04448_04480 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04448 screenA606900Boundary04480 screenA606900Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 4448 screenA606900Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows04480_04512 : List CellEndpoint := [
  ⟨4153665,4398478⟩,
  ⟨4153563,4398381⟩,
  ⟨4153461,4398284⟩,
  ⟨4153359,4398187⟩,
  ⟨4153257,4398090⟩,
  ⟨4153155,4397993⟩,
  ⟨4153053,4397897⟩,
  ⟨4152951,4397800⟩,
  ⟨4152849,4397703⟩,
  ⟨4152747,4397606⟩,
  ⟨4152646,4397510⟩,
  ⟨4152544,4397413⟩,
  ⟨4152442,4397316⟩,
  ⟨4152340,4397220⟩,
  ⟨4152238,4397123⟩,
  ⟨4152136,4397026⟩,
  ⟨4152035,4396930⟩,
  ⟨4151933,4396833⟩,
  ⟨4151831,4396737⟩,
  ⟨4151729,4396640⟩,
  ⟨4151628,4396543⟩,
  ⟨4151526,4396447⟩,
  ⟨4151424,4396350⟩,
  ⟨4151323,4396254⟩,
  ⟨4151221,4396158⟩,
  ⟨4151120,4396061⟩,
  ⟨4151018,4395965⟩,
  ⟨4150917,4395868⟩,
  ⟨4150815,4395772⟩,
  ⟨4150713,4395676⟩,
  ⟨4150612,4395579⟩,
  ⟨4150511,4395483⟩
]

theorem screenA606900Block04480_04512 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04480 screenA606900Boundary04512 screenA606900Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 4480 screenA606900Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows04512_04544 : List CellEndpoint := [
  ⟨4150409,4395387⟩,
  ⟨4150308,4395290⟩,
  ⟨4150206,4395194⟩,
  ⟨4150105,4395098⟩,
  ⟨4150004,4395002⟩,
  ⟨4149902,4394906⟩,
  ⟨4149801,4394809⟩,
  ⟨4149700,4394713⟩,
  ⟨4149598,4394617⟩,
  ⟨4149497,4394521⟩,
  ⟨4149396,4394425⟩,
  ⟨4149295,4394329⟩,
  ⟨4149193,4394233⟩,
  ⟨4149092,4394137⟩,
  ⟨4148991,4394041⟩,
  ⟨4148890,4393945⟩,
  ⟨4148789,4393849⟩,
  ⟨4148688,4393753⟩,
  ⟨4148587,4393657⟩,
  ⟨4148486,4393561⟩,
  ⟨4148385,4393465⟩,
  ⟨4148283,4393369⟩,
  ⟨4148182,4393273⟩,
  ⟨4148082,4393177⟩,
  ⟨4147981,4393082⟩,
  ⟨4147880,4392986⟩,
  ⟨4147779,4392890⟩,
  ⟨4147678,4392794⟩,
  ⟨4147577,4392698⟩,
  ⟨4147476,4392603⟩,
  ⟨4147375,4392507⟩,
  ⟨4147274,4392411⟩
]

theorem screenA606900Block04512_04544 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04512 screenA606900Boundary04544 screenA606900Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 4512 screenA606900Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows04544_04576 : List CellEndpoint := [
  ⟨4147174,4392316⟩,
  ⟨4147073,4392220⟩,
  ⟨4146972,4392124⟩,
  ⟨4146871,4392029⟩,
  ⟨4146771,4391933⟩,
  ⟨4146670,4391838⟩,
  ⟨4146569,4391742⟩,
  ⟨4146469,4391646⟩,
  ⟨4146368,4391551⟩,
  ⟨4146267,4391455⟩,
  ⟨4146167,4391360⟩,
  ⟨4146066,4391264⟩,
  ⟨4145966,4391169⟩,
  ⟨4145865,4391074⟩,
  ⟨4145765,4390978⟩,
  ⟨4145664,4390883⟩,
  ⟨4145564,4390787⟩,
  ⟨4145463,4390692⟩,
  ⟨4145363,4390597⟩,
  ⟨4145262,4390501⟩,
  ⟨4145162,4390406⟩,
  ⟨4145061,4390311⟩,
  ⟨4144961,4390216⟩,
  ⟨4144861,4390120⟩,
  ⟨4144760,4390025⟩,
  ⟨4144660,4389930⟩,
  ⟨4144560,4389835⟩,
  ⟨4144460,4389740⟩,
  ⟨4144359,4389644⟩,
  ⟨4144259,4389549⟩,
  ⟨4144159,4389454⟩,
  ⟨4144059,4389359⟩
]

theorem screenA606900Block04544_04576 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04544 screenA606900Boundary04576 screenA606900Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 4544 screenA606900Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows04576_04608 : List CellEndpoint := [
  ⟨4143959,4389264⟩,
  ⟨4143858,4389169⟩,
  ⟨4143758,4389074⟩,
  ⟨4143658,4388979⟩,
  ⟨4143558,4388884⟩,
  ⟨4143458,4388789⟩,
  ⟨4143358,4388694⟩,
  ⟨4143258,4388599⟩,
  ⟨4143158,4388504⟩,
  ⟨4143058,4388409⟩,
  ⟨4142958,4388314⟩,
  ⟨4142858,4388220⟩,
  ⟨4142758,4388125⟩,
  ⟨4142658,4388030⟩,
  ⟨4142558,4387935⟩,
  ⟨4142458,4387840⟩,
  ⟨4142359,4387746⟩,
  ⟨4142259,4387651⟩,
  ⟨4142159,4387556⟩,
  ⟨4142059,4387461⟩,
  ⟨4141959,4387367⟩,
  ⟨4141860,4387272⟩,
  ⟨4141760,4387177⟩,
  ⟨4141660,4387083⟩,
  ⟨4141560,4386988⟩,
  ⟨4141461,4386894⟩,
  ⟨4141361,4386799⟩,
  ⟨4141261,4386704⟩,
  ⟨4141162,4386610⟩,
  ⟨4141062,4386515⟩,
  ⟨4140963,4386421⟩,
  ⟨4140863,4386326⟩
]

theorem screenA606900Block04576_04608 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04576 screenA606900Boundary04608 screenA606900Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 4576 screenA606900Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows04096_04160 : List CellEndpoint := screenA606900Rows04096_04128++screenA606900Rows04128_04160
theorem screenA606900Block04096_04160 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04096 screenA606900Boundary04160 screenA606900Rows04096_04160 :=
  screenA606900Block04096_04128.append screenA606900Block04128_04160

def screenA606900Rows04160_04224 : List CellEndpoint := screenA606900Rows04160_04192++screenA606900Rows04192_04224
theorem screenA606900Block04160_04224 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04160 screenA606900Boundary04224 screenA606900Rows04160_04224 :=
  screenA606900Block04160_04192.append screenA606900Block04192_04224

def screenA606900Rows04096_04224 : List CellEndpoint := screenA606900Rows04096_04160++screenA606900Rows04160_04224
theorem screenA606900Block04096_04224 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04096 screenA606900Boundary04224 screenA606900Rows04096_04224 :=
  screenA606900Block04096_04160.append screenA606900Block04160_04224

def screenA606900Rows04224_04288 : List CellEndpoint := screenA606900Rows04224_04256++screenA606900Rows04256_04288
theorem screenA606900Block04224_04288 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04224 screenA606900Boundary04288 screenA606900Rows04224_04288 :=
  screenA606900Block04224_04256.append screenA606900Block04256_04288

def screenA606900Rows04288_04352 : List CellEndpoint := screenA606900Rows04288_04320++screenA606900Rows04320_04352
theorem screenA606900Block04288_04352 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04288 screenA606900Boundary04352 screenA606900Rows04288_04352 :=
  screenA606900Block04288_04320.append screenA606900Block04320_04352

def screenA606900Rows04224_04352 : List CellEndpoint := screenA606900Rows04224_04288++screenA606900Rows04288_04352
theorem screenA606900Block04224_04352 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04224 screenA606900Boundary04352 screenA606900Rows04224_04352 :=
  screenA606900Block04224_04288.append screenA606900Block04288_04352

def screenA606900Rows04096_04352 : List CellEndpoint := screenA606900Rows04096_04224++screenA606900Rows04224_04352
theorem screenA606900Block04096_04352 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04096 screenA606900Boundary04352 screenA606900Rows04096_04352 :=
  screenA606900Block04096_04224.append screenA606900Block04224_04352

def screenA606900Rows04352_04416 : List CellEndpoint := screenA606900Rows04352_04384++screenA606900Rows04384_04416
theorem screenA606900Block04352_04416 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04352 screenA606900Boundary04416 screenA606900Rows04352_04416 :=
  screenA606900Block04352_04384.append screenA606900Block04384_04416

def screenA606900Rows04416_04480 : List CellEndpoint := screenA606900Rows04416_04448++screenA606900Rows04448_04480
theorem screenA606900Block04416_04480 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04416 screenA606900Boundary04480 screenA606900Rows04416_04480 :=
  screenA606900Block04416_04448.append screenA606900Block04448_04480

def screenA606900Rows04352_04480 : List CellEndpoint := screenA606900Rows04352_04416++screenA606900Rows04416_04480
theorem screenA606900Block04352_04480 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04352 screenA606900Boundary04480 screenA606900Rows04352_04480 :=
  screenA606900Block04352_04416.append screenA606900Block04416_04480

def screenA606900Rows04480_04544 : List CellEndpoint := screenA606900Rows04480_04512++screenA606900Rows04512_04544
theorem screenA606900Block04480_04544 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04480 screenA606900Boundary04544 screenA606900Rows04480_04544 :=
  screenA606900Block04480_04512.append screenA606900Block04512_04544

def screenA606900Rows04544_04608 : List CellEndpoint := screenA606900Rows04544_04576++screenA606900Rows04576_04608
theorem screenA606900Block04544_04608 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04544 screenA606900Boundary04608 screenA606900Rows04544_04608 :=
  screenA606900Block04544_04576.append screenA606900Block04576_04608

def screenA606900Rows04480_04608 : List CellEndpoint := screenA606900Rows04480_04544++screenA606900Rows04544_04608
theorem screenA606900Block04480_04608 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04480 screenA606900Boundary04608 screenA606900Rows04480_04608 :=
  screenA606900Block04480_04544.append screenA606900Block04544_04608

def screenA606900Rows04352_04608 : List CellEndpoint := screenA606900Rows04352_04480++screenA606900Rows04480_04608
theorem screenA606900Block04352_04608 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04352 screenA606900Boundary04608 screenA606900Rows04352_04608 :=
  screenA606900Block04352_04480.append screenA606900Block04480_04608

def screenA606900Rows04096_04608 : List CellEndpoint := screenA606900Rows04096_04352++screenA606900Rows04352_04608
theorem screenA606900Block04096_04608 : GridCertificateBlock screenA606900Parameters screenA606900Boundary04096 screenA606900Boundary04608 screenA606900Rows04096_04608 :=
  screenA606900Block04096_04352.append screenA606900Block04352_04608

end V8.RealModel.ScreenGrid
