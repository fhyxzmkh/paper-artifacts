import V8Math.ScreenA148300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA148300Rows02048_02080 : List CellEndpoint := [
  ⟨4172789,4416745⟩,
  ⟨4172567,4416534⟩,
  ⟨4172345,4416323⟩,
  ⟨4172123,4416112⟩,
  ⟨4171901,4415902⟩,
  ⟨4171679,4415691⟩,
  ⟨4171457,4415480⟩,
  ⟨4171235,4415270⟩,
  ⟨4171014,4415059⟩,
  ⟨4170792,4414849⟩,
  ⟨4170571,4414638⟩,
  ⟨4170350,4414428⟩,
  ⟨4170128,4414218⟩,
  ⟨4169907,4414008⟩,
  ⟨4169686,4413798⟩,
  ⟨4169465,4413588⟩,
  ⟨4169245,4413379⟩,
  ⟨4169024,4413169⟩,
  ⟨4168803,4412959⟩,
  ⟨4168583,4412750⟩,
  ⟨4168362,4412541⟩,
  ⟨4168142,4412331⟩,
  ⟨4167922,4412122⟩,
  ⟨4167702,4411913⟩,
  ⟨4167482,4411704⟩,
  ⟨4167262,4411495⟩,
  ⟨4167042,4411286⟩,
  ⟨4166822,4411078⟩,
  ⟨4166602,4410869⟩,
  ⟨4166383,4410660⟩,
  ⟨4166163,4410452⟩,
  ⟨4165944,4410244⟩
]

theorem screenA148300Block02048_02080 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02048 screenA148300Boundary02080 screenA148300Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 2048 screenA148300Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows02080_02112 : List CellEndpoint := [
  ⟨4165725,4410035⟩,
  ⟨4165505,4409827⟩,
  ⟨4165286,4409619⟩,
  ⟨4165067,4409411⟩,
  ⟨4164848,4409203⟩,
  ⟨4164630,4408995⟩,
  ⟨4164411,4408788⟩,
  ⟨4164192,4408580⟩,
  ⟨4163974,4408372⟩,
  ⟨4163755,4408165⟩,
  ⟨4163537,4407958⟩,
  ⟨4163319,4407750⟩,
  ⟨4163101,4407543⟩,
  ⟨4162883,4407336⟩,
  ⟨4162665,4407129⟩,
  ⟨4162447,4406922⟩,
  ⟨4162229,4406715⟩,
  ⟨4162011,4406509⟩,
  ⟨4161794,4406302⟩,
  ⟨4161576,4406096⟩,
  ⟨4161359,4405889⟩,
  ⟨4161142,4405683⟩,
  ⟨4160924,4405476⟩,
  ⟨4160707,4405270⟩,
  ⟨4160490,4405064⟩,
  ⟨4160273,4404858⟩,
  ⟨4160056,4404652⟩,
  ⟨4159840,4404446⟩,
  ⟨4159623,4404241⟩,
  ⟨4159406,4404035⟩,
  ⟨4159190,4403829⟩,
  ⟨4158974,4403624⟩
]

theorem screenA148300Block02080_02112 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02080 screenA148300Boundary02112 screenA148300Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 2080 screenA148300Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows02112_02144 : List CellEndpoint := [
  ⟨4158757,4403418⟩,
  ⟨4158541,4403213⟩,
  ⟨4158325,4403008⟩,
  ⟨4158109,4402803⟩,
  ⟨4157893,4402598⟩,
  ⟨4157677,4402393⟩,
  ⟨4157462,4402188⟩,
  ⟨4157246,4401983⟩,
  ⟨4157030,4401779⟩,
  ⟨4156815,4401574⟩,
  ⟨4156600,4401369⟩,
  ⟨4156384,4401165⟩,
  ⟨4156169,4400961⟩,
  ⟨4155954,4400756⟩,
  ⟨4155739,4400552⟩,
  ⟨4155524,4400348⟩,
  ⟨4155309,4400144⟩,
  ⟨4155094,4399940⟩,
  ⟨4154880,4399736⟩,
  ⟨4154665,4399533⟩,
  ⟨4154451,4399329⟩,
  ⟨4154236,4399126⟩,
  ⟨4154022,4398922⟩,
  ⟨4153808,4398719⟩,
  ⟨4153594,4398515⟩,
  ⟨4153380,4398312⟩,
  ⟨4153166,4398109⟩,
  ⟨4152952,4397906⟩,
  ⟨4152738,4397703⟩,
  ⟨4152525,4397500⟩,
  ⟨4152311,4397298⟩,
  ⟨4152098,4397095⟩
]

theorem screenA148300Block02112_02144 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02112 screenA148300Boundary02144 screenA148300Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 2112 screenA148300Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows02144_02176 : List CellEndpoint := [
  ⟨4151884,4396892⟩,
  ⟨4151671,4396690⟩,
  ⟨4151458,4396487⟩,
  ⟨4151245,4396285⟩,
  ⟨4151032,4396083⟩,
  ⟨4150819,4395881⟩,
  ⟨4150606,4395678⟩,
  ⟨4150393,4395476⟩,
  ⟨4150181,4395275⟩,
  ⟨4149968,4395073⟩,
  ⟨4149755,4394871⟩,
  ⟨4149543,4394669⟩,
  ⟨4149331,4394468⟩,
  ⟨4149119,4394266⟩,
  ⟨4148906,4394065⟩,
  ⟨4148694,4393863⟩,
  ⟨4148482,4393662⟩,
  ⟨4148271,4393461⟩,
  ⟨4148059,4393260⟩,
  ⟨4147847,4393059⟩,
  ⟨4147635,4392858⟩,
  ⟨4147424,4392657⟩,
  ⟨4147213,4392457⟩,
  ⟨4147001,4392256⟩,
  ⟨4146790,4392055⟩,
  ⟨4146579,4391855⟩,
  ⟨4146368,4391655⟩,
  ⟨4146157,4391454⟩,
  ⟨4145946,4391254⟩,
  ⟨4145735,4391054⟩,
  ⟨4145524,4390854⟩,
  ⟨4145314,4390654⟩
]

theorem screenA148300Block02144_02176 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02144 screenA148300Boundary02176 screenA148300Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 2144 screenA148300Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows02176_02208 : List CellEndpoint := [
  ⟨4145103,4390454⟩,
  ⟨4144893,4390254⟩,
  ⟨4144682,4390054⟩,
  ⟨4144472,4389855⟩,
  ⟨4144262,4389655⟩,
  ⟨4144052,4389456⟩,
  ⟨4143842,4389256⟩,
  ⟨4143632,4389057⟩,
  ⟨4143422,4388858⟩,
  ⟨4143212,4388659⟩,
  ⟨4143002,4388460⟩,
  ⟨4142793,4388261⟩,
  ⟨4142583,4388062⟩,
  ⟨4142374,4387863⟩,
  ⟨4142164,4387664⟩,
  ⟨4141955,4387466⟩,
  ⟨4141746,4387267⟩,
  ⟨4141537,4387069⟩,
  ⟨4141328,4386870⟩,
  ⟨4141119,4386672⟩,
  ⟨4140910,4386474⟩,
  ⟨4140701,4386275⟩,
  ⟨4140493,4386077⟩,
  ⟨4140284,4385879⟩,
  ⟨4140076,4385682⟩,
  ⟨4139867,4385484⟩,
  ⟨4139659,4385286⟩,
  ⟨4139451,4385088⟩,
  ⟨4139243,4384891⟩,
  ⟨4139034,4384693⟩,
  ⟨4138827,4384496⟩,
  ⟨4138619,4384298⟩
]

theorem screenA148300Block02176_02208 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02176 screenA148300Boundary02208 screenA148300Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 2176 screenA148300Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows02208_02240 : List CellEndpoint := [
  ⟨4138411,4384101⟩,
  ⟨4138203,4383904⟩,
  ⟨4137995,4383707⟩,
  ⟨4137788,4383510⟩,
  ⟨4137580,4383313⟩,
  ⟨4137373,4383116⟩,
  ⟨4137166,4382919⟩,
  ⟨4136959,4382723⟩,
  ⟨4136751,4382526⟩,
  ⟨4136544,4382330⟩,
  ⟨4136337,4382133⟩,
  ⟨4136130,4381937⟩,
  ⟨4135924,4381740⟩,
  ⟨4135717,4381544⟩,
  ⟨4135510,4381348⟩,
  ⟨4135304,4381152⟩,
  ⟨4135097,4380956⟩,
  ⟨4134891,4380760⟩,
  ⟨4134685,4380564⟩,
  ⟨4134478,4380369⟩,
  ⟨4134272,4380173⟩,
  ⟨4134066,4379978⟩,
  ⟨4133860,4379782⟩,
  ⟨4133654,4379587⟩,
  ⟨4133449,4379391⟩,
  ⟨4133243,4379196⟩,
  ⟨4133037,4379001⟩,
  ⟨4132832,4378806⟩,
  ⟨4132626,4378611⟩,
  ⟨4132421,4378416⟩,
  ⟨4132216,4378221⟩,
  ⟨4132010,4378026⟩
]

theorem screenA148300Block02208_02240 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02208 screenA148300Boundary02240 screenA148300Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 2208 screenA148300Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows02240_02272 : List CellEndpoint := [
  ⟨4131805,4377832⟩,
  ⟨4131600,4377637⟩,
  ⟨4131395,4377442⟩,
  ⟨4131190,4377248⟩,
  ⟨4130985,4377054⟩,
  ⟨4130781,4376859⟩,
  ⟨4130576,4376665⟩,
  ⟨4130372,4376471⟩,
  ⟨4130167,4376277⟩,
  ⟨4129963,4376083⟩,
  ⟨4129758,4375889⟩,
  ⟨4129554,4375695⟩,
  ⟨4129350,4375501⟩,
  ⟨4129146,4375308⟩,
  ⟨4128942,4375114⟩,
  ⟨4128738,4374921⟩,
  ⟨4128534,4374727⟩,
  ⟨4128330,4374534⟩,
  ⟨4128127,4374341⟩,
  ⟨4127923,4374147⟩,
  ⟨4127720,4373954⟩,
  ⟨4127516,4373761⟩,
  ⟨4127313,4373568⟩,
  ⟨4127110,4373375⟩,
  ⟨4126906,4373183⟩,
  ⟨4126703,4372990⟩,
  ⟨4126500,4372797⟩,
  ⟨4126297,4372605⟩,
  ⟨4126094,4372412⟩,
  ⟨4125892,4372220⟩,
  ⟨4125689,4372027⟩,
  ⟨4125486,4371835⟩
]

theorem screenA148300Block02240_02272 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02240 screenA148300Boundary02272 screenA148300Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 2240 screenA148300Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows02272_02304 : List CellEndpoint := [
  ⟨4125284,4371643⟩,
  ⟨4125081,4371451⟩,
  ⟨4124879,4371259⟩,
  ⟨4124677,4371067⟩,
  ⟨4124474,4370875⟩,
  ⟨4124272,4370683⟩,
  ⟨4124070,4370491⟩,
  ⟨4123868,4370300⟩,
  ⟨4123666,4370108⟩,
  ⟨4123465,4369917⟩,
  ⟨4123263,4369725⟩,
  ⟨4123061,4369534⟩,
  ⟨4122860,4369343⟩,
  ⟨4122658,4369151⟩,
  ⟨4122457,4368960⟩,
  ⟨4122255,4368769⟩,
  ⟨4122054,4368578⟩,
  ⟨4121853,4368387⟩,
  ⟨4121652,4368196⟩,
  ⟨4121451,4368006⟩,
  ⟨4121250,4367815⟩,
  ⟨4121049,4367624⟩,
  ⟨4120848,4367434⟩,
  ⟨4120647,4367243⟩,
  ⟨4120447,4367053⟩,
  ⟨4120246,4366863⟩,
  ⟨4120046,4366673⟩,
  ⟨4119845,4366482⟩,
  ⟨4119645,4366292⟩,
  ⟨4119445,4366102⟩,
  ⟨4119245,4365912⟩,
  ⟨4119045,4365723⟩
]

theorem screenA148300Block02272_02304 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02272 screenA148300Boundary02304 screenA148300Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 2272 screenA148300Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows02304_02336 : List CellEndpoint := [
  ⟨4118844,4365533⟩,
  ⟨4118645,4365343⟩,
  ⟨4118445,4365154⟩,
  ⟨4118245,4364964⟩,
  ⟨4118045,4364775⟩,
  ⟨4117846,4364585⟩,
  ⟨4117646,4364396⟩,
  ⟨4117447,4364207⟩,
  ⟨4117247,4364017⟩,
  ⟨4117048,4363828⟩,
  ⟨4116849,4363639⟩,
  ⟨4116650,4363450⟩,
  ⟨4116450,4363261⟩,
  ⟨4116251,4363073⟩,
  ⟨4116053,4362884⟩,
  ⟨4115854,4362695⟩,
  ⟨4115655,4362507⟩,
  ⟨4115456,4362318⟩,
  ⟨4115258,4362130⟩,
  ⟨4115059,4361941⟩,
  ⟨4114861,4361753⟩,
  ⟨4114662,4361565⟩,
  ⟨4114464,4361377⟩,
  ⟨4114266,4361189⟩,
  ⟨4114067,4361001⟩,
  ⟨4113869,4360813⟩,
  ⟨4113671,4360625⟩,
  ⟨4113473,4360437⟩,
  ⟨4113276,4360250⟩,
  ⟨4113078,4360062⟩,
  ⟨4112880,4359874⟩,
  ⟨4112683,4359687⟩
]

theorem screenA148300Block02304_02336 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02304 screenA148300Boundary02336 screenA148300Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 2304 screenA148300Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows02336_02368 : List CellEndpoint := [
  ⟨4112485,4359499⟩,
  ⟨4112287,4359312⟩,
  ⟨4112090,4359125⟩,
  ⟨4111893,4358938⟩,
  ⟨4111696,4358751⟩,
  ⟨4111498,4358564⟩,
  ⟨4111301,4358377⟩,
  ⟨4111104,4358190⟩,
  ⟨4110907,4358003⟩,
  ⟨4110710,4357816⟩,
  ⟨4110514,4357629⟩,
  ⟨4110317,4357443⟩,
  ⟨4110120,4357256⟩,
  ⟨4109924,4357070⟩,
  ⟨4109727,4356883⟩,
  ⟨4109531,4356697⟩,
  ⟨4109334,4356511⟩,
  ⟨4109138,4356325⟩,
  ⟨4108942,4356139⟩,
  ⟨4108746,4355953⟩,
  ⟨4108550,4355767⟩,
  ⟨4108354,4355581⟩,
  ⟨4108158,4355395⟩,
  ⟨4107962,4355209⟩,
  ⟨4107766,4355023⟩,
  ⟨4107571,4354838⟩,
  ⟨4107375,4354652⟩,
  ⟨4107180,4354467⟩,
  ⟨4106984,4354281⟩,
  ⟨4106789,4354096⟩,
  ⟨4106594,4353911⟩,
  ⟨4106398,4353726⟩
]

theorem screenA148300Block02336_02368 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02336 screenA148300Boundary02368 screenA148300Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 2336 screenA148300Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows02368_02400 : List CellEndpoint := [
  ⟨4106203,4353541⟩,
  ⟨4106008,4353356⟩,
  ⟨4105813,4353171⟩,
  ⟨4105618,4352986⟩,
  ⟨4105423,4352801⟩,
  ⟨4105229,4352616⟩,
  ⟨4105034,4352431⟩,
  ⟨4104839,4352247⟩,
  ⟨4104645,4352062⟩,
  ⟨4104450,4351878⟩,
  ⟨4104256,4351693⟩,
  ⟨4104061,4351509⟩,
  ⟨4103867,4351325⟩,
  ⟨4103673,4351141⟩,
  ⟨4103479,4350957⟩,
  ⟨4103285,4350773⟩,
  ⟨4103091,4350589⟩,
  ⟨4102897,4350405⟩,
  ⟨4102703,4350221⟩,
  ⟨4102509,4350037⟩,
  ⟨4102316,4349853⟩,
  ⟨4102122,4349670⟩,
  ⟨4101929,4349486⟩,
  ⟨4101735,4349303⟩,
  ⟨4101542,4349119⟩,
  ⟨4101348,4348936⟩,
  ⟨4101155,4348753⟩,
  ⟨4100962,4348569⟩,
  ⟨4100769,4348386⟩,
  ⟨4100576,4348203⟩,
  ⟨4100383,4348020⟩,
  ⟨4100190,4347837⟩
]

theorem screenA148300Block02368_02400 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02368 screenA148300Boundary02400 screenA148300Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 2368 screenA148300Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows02400_02432 : List CellEndpoint := [
  ⟨4099997,4347654⟩,
  ⟨4099804,4347472⟩,
  ⟨4099612,4347289⟩,
  ⟨4099419,4347106⟩,
  ⟨4099227,4346924⟩,
  ⟨4099034,4346741⟩,
  ⟨4098842,4346559⟩,
  ⟨4098649,4346376⟩,
  ⟨4098457,4346194⟩,
  ⟨4098265,4346012⟩,
  ⟨4098073,4345830⟩,
  ⟨4097881,4345648⟩,
  ⟨4097689,4345465⟩,
  ⟨4097497,4345284⟩,
  ⟨4097305,4345102⟩,
  ⟨4097114,4344920⟩,
  ⟨4096922,4344738⟩,
  ⟨4096730,4344556⟩,
  ⟨4096539,4344375⟩,
  ⟨4096347,4344193⟩,
  ⟨4096156,4344012⟩,
  ⟨4095965,4343830⟩,
  ⟨4095773,4343649⟩,
  ⟨4095582,4343468⟩,
  ⟨4095391,4343286⟩,
  ⟨4095200,4343105⟩,
  ⟨4095009,4342924⟩,
  ⟨4094818,4342743⟩,
  ⟨4094627,4342562⟩,
  ⟨4094437,4342381⟩,
  ⟨4094246,4342201⟩,
  ⟨4094055,4342020⟩
]

theorem screenA148300Block02400_02432 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02400 screenA148300Boundary02432 screenA148300Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 2400 screenA148300Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows02432_02464 : List CellEndpoint := [
  ⟨4093865,4341839⟩,
  ⟨4093674,4341658⟩,
  ⟨4093484,4341478⟩,
  ⟨4093294,4341297⟩,
  ⟨4093103,4341117⟩,
  ⟨4092913,4340937⟩,
  ⟨4092723,4340756⟩,
  ⟨4092533,4340576⟩,
  ⟨4092343,4340396⟩,
  ⟨4092153,4340216⟩,
  ⟨4091963,4340036⟩,
  ⟨4091774,4339856⟩,
  ⟨4091584,4339676⟩,
  ⟨4091394,4339496⟩,
  ⟨4091205,4339317⟩,
  ⟨4091015,4339137⟩,
  ⟨4090826,4338957⟩,
  ⟨4090637,4338778⟩,
  ⟨4090447,4338598⟩,
  ⟨4090258,4338419⟩,
  ⟨4090069,4338240⟩,
  ⟨4089880,4338060⟩,
  ⟨4089691,4337881⟩,
  ⟨4089502,4337702⟩,
  ⟨4089313,4337523⟩,
  ⟨4089124,4337344⟩,
  ⟨4088936,4337165⟩,
  ⟨4088747,4336986⟩,
  ⟨4088558,4336807⟩,
  ⟨4088370,4336629⟩,
  ⟨4088181,4336450⟩,
  ⟨4087993,4336271⟩
]

theorem screenA148300Block02432_02464 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02432 screenA148300Boundary02464 screenA148300Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 2432 screenA148300Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows02464_02496 : List CellEndpoint := [
  ⟨4087805,4336093⟩,
  ⟨4087616,4335914⟩,
  ⟨4087428,4335736⟩,
  ⟨4087240,4335558⟩,
  ⟨4087052,4335379⟩,
  ⟨4086864,4335201⟩,
  ⟨4086676,4335023⟩,
  ⟨4086488,4334845⟩,
  ⟨4086301,4334667⟩,
  ⟨4086113,4334489⟩,
  ⟨4085925,4334311⟩,
  ⟨4085738,4334133⟩,
  ⟨4085550,4333955⟩,
  ⟨4085363,4333778⟩,
  ⟨4085175,4333600⟩,
  ⟨4084988,4333422⟩,
  ⟨4084801,4333245⟩,
  ⟨4084614,4333068⟩,
  ⟨4084427,4332890⟩,
  ⟨4084240,4332713⟩,
  ⟨4084053,4332536⟩,
  ⟨4083866,4332358⟩,
  ⟨4083679,4332181⟩,
  ⟨4083492,4332004⟩,
  ⟨4083306,4331827⟩,
  ⟨4083119,4331650⟩,
  ⟨4082932,4331474⟩,
  ⟨4082746,4331297⟩,
  ⟨4082559,4331120⟩,
  ⟨4082373,4330943⟩,
  ⟨4082187,4330767⟩,
  ⟨4082001,4330590⟩
]

theorem screenA148300Block02464_02496 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02464 screenA148300Boundary02496 screenA148300Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 2464 screenA148300Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows02496_02528 : List CellEndpoint := [
  ⟨4081815,4330414⟩,
  ⟨4081628,4330237⟩,
  ⟨4081442,4330061⟩,
  ⟨4081256,4329885⟩,
  ⟨4081071,4329709⟩,
  ⟨4080885,4329532⟩,
  ⟨4080699,4329356⟩,
  ⟨4080513,4329180⟩,
  ⟨4080328,4329004⟩,
  ⟨4080142,4328828⟩,
  ⟨4079957,4328653⟩,
  ⟨4079771,4328477⟩,
  ⟨4079586,4328301⟩,
  ⟨4079401,4328126⟩,
  ⟨4079215,4327950⟩,
  ⟨4079030,4327774⟩,
  ⟨4078845,4327599⟩,
  ⟨4078660,4327424⟩,
  ⟨4078475,4327248⟩,
  ⟨4078290,4327073⟩,
  ⟨4078106,4326898⟩,
  ⟨4077921,4326723⟩,
  ⟨4077736,4326548⟩,
  ⟨4077551,4326373⟩,
  ⟨4077367,4326198⟩,
  ⟨4077182,4326023⟩,
  ⟨4076998,4325848⟩,
  ⟨4076814,4325673⟩,
  ⟨4076629,4325499⟩,
  ⟨4076445,4325324⟩,
  ⟨4076261,4325149⟩,
  ⟨4076077,4324975⟩
]

theorem screenA148300Block02496_02528 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02496 screenA148300Boundary02528 screenA148300Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 2496 screenA148300Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows02528_02560 : List CellEndpoint := [
  ⟨4075893,4324800⟩,
  ⟨4075709,4324626⟩,
  ⟨4075525,4324452⟩,
  ⟨4075341,4324277⟩,
  ⟨4075157,4324103⟩,
  ⟨4074974,4323929⟩,
  ⟨4074790,4323755⟩,
  ⟨4074606,4323581⟩,
  ⟨4074423,4323407⟩,
  ⟨4074239,4323233⟩,
  ⟨4074056,4323059⟩,
  ⟨4073873,4322886⟩,
  ⟨4073690,4322712⟩,
  ⟨4073506,4322538⟩,
  ⟨4073323,4322365⟩,
  ⟨4073140,4322191⟩,
  ⟨4072957,4322018⟩,
  ⟨4072774,4321844⟩,
  ⟨4072591,4321671⟩,
  ⟨4072409,4321498⟩,
  ⟨4072226,4321325⟩,
  ⟨4072043,4321152⟩,
  ⟨4071861,4320978⟩,
  ⟨4071678,4320805⟩,
  ⟨4071496,4320633⟩,
  ⟨4071313,4320460⟩,
  ⟨4071131,4320287⟩,
  ⟨4070948,4320114⟩,
  ⟨4070766,4319941⟩,
  ⟨4070584,4319769⟩,
  ⟨4070402,4319596⟩,
  ⟨4070220,4319424⟩
]

theorem screenA148300Block02528_02560 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02528 screenA148300Boundary02560 screenA148300Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 2528 screenA148300Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows02048_02112 : List CellEndpoint := screenA148300Rows02048_02080++screenA148300Rows02080_02112
theorem screenA148300Block02048_02112 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02048 screenA148300Boundary02112 screenA148300Rows02048_02112 :=
  screenA148300Block02048_02080.append screenA148300Block02080_02112

def screenA148300Rows02112_02176 : List CellEndpoint := screenA148300Rows02112_02144++screenA148300Rows02144_02176
theorem screenA148300Block02112_02176 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02112 screenA148300Boundary02176 screenA148300Rows02112_02176 :=
  screenA148300Block02112_02144.append screenA148300Block02144_02176

def screenA148300Rows02048_02176 : List CellEndpoint := screenA148300Rows02048_02112++screenA148300Rows02112_02176
theorem screenA148300Block02048_02176 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02048 screenA148300Boundary02176 screenA148300Rows02048_02176 :=
  screenA148300Block02048_02112.append screenA148300Block02112_02176

def screenA148300Rows02176_02240 : List CellEndpoint := screenA148300Rows02176_02208++screenA148300Rows02208_02240
theorem screenA148300Block02176_02240 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02176 screenA148300Boundary02240 screenA148300Rows02176_02240 :=
  screenA148300Block02176_02208.append screenA148300Block02208_02240

def screenA148300Rows02240_02304 : List CellEndpoint := screenA148300Rows02240_02272++screenA148300Rows02272_02304
theorem screenA148300Block02240_02304 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02240 screenA148300Boundary02304 screenA148300Rows02240_02304 :=
  screenA148300Block02240_02272.append screenA148300Block02272_02304

def screenA148300Rows02176_02304 : List CellEndpoint := screenA148300Rows02176_02240++screenA148300Rows02240_02304
theorem screenA148300Block02176_02304 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02176 screenA148300Boundary02304 screenA148300Rows02176_02304 :=
  screenA148300Block02176_02240.append screenA148300Block02240_02304

def screenA148300Rows02048_02304 : List CellEndpoint := screenA148300Rows02048_02176++screenA148300Rows02176_02304
theorem screenA148300Block02048_02304 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02048 screenA148300Boundary02304 screenA148300Rows02048_02304 :=
  screenA148300Block02048_02176.append screenA148300Block02176_02304

def screenA148300Rows02304_02368 : List CellEndpoint := screenA148300Rows02304_02336++screenA148300Rows02336_02368
theorem screenA148300Block02304_02368 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02304 screenA148300Boundary02368 screenA148300Rows02304_02368 :=
  screenA148300Block02304_02336.append screenA148300Block02336_02368

def screenA148300Rows02368_02432 : List CellEndpoint := screenA148300Rows02368_02400++screenA148300Rows02400_02432
theorem screenA148300Block02368_02432 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02368 screenA148300Boundary02432 screenA148300Rows02368_02432 :=
  screenA148300Block02368_02400.append screenA148300Block02400_02432

def screenA148300Rows02304_02432 : List CellEndpoint := screenA148300Rows02304_02368++screenA148300Rows02368_02432
theorem screenA148300Block02304_02432 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02304 screenA148300Boundary02432 screenA148300Rows02304_02432 :=
  screenA148300Block02304_02368.append screenA148300Block02368_02432

def screenA148300Rows02432_02496 : List CellEndpoint := screenA148300Rows02432_02464++screenA148300Rows02464_02496
theorem screenA148300Block02432_02496 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02432 screenA148300Boundary02496 screenA148300Rows02432_02496 :=
  screenA148300Block02432_02464.append screenA148300Block02464_02496

def screenA148300Rows02496_02560 : List CellEndpoint := screenA148300Rows02496_02528++screenA148300Rows02528_02560
theorem screenA148300Block02496_02560 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02496 screenA148300Boundary02560 screenA148300Rows02496_02560 :=
  screenA148300Block02496_02528.append screenA148300Block02528_02560

def screenA148300Rows02432_02560 : List CellEndpoint := screenA148300Rows02432_02496++screenA148300Rows02496_02560
theorem screenA148300Block02432_02560 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02432 screenA148300Boundary02560 screenA148300Rows02432_02560 :=
  screenA148300Block02432_02496.append screenA148300Block02496_02560

def screenA148300Rows02304_02560 : List CellEndpoint := screenA148300Rows02304_02432++screenA148300Rows02432_02560
theorem screenA148300Block02304_02560 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02304 screenA148300Boundary02560 screenA148300Rows02304_02560 :=
  screenA148300Block02304_02432.append screenA148300Block02432_02560

def screenA148300Rows02048_02560 : List CellEndpoint := screenA148300Rows02048_02304++screenA148300Rows02304_02560
theorem screenA148300Block02048_02560 : GridCertificateBlock screenA148300Parameters screenA148300Boundary02048 screenA148300Boundary02560 screenA148300Rows02048_02560 :=
  screenA148300Block02048_02304.append screenA148300Block02304_02560

end V8.RealModel.ScreenGrid
