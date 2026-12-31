import V8Math.ScreenA353500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA353500Rows01024_01056 : List CellEndpoint := [
  ⟨4668182,4889500⟩,
  ⟨4667781,4889115⟩,
  ⟨4667381,4888731⟩,
  ⟨4666981,4888348⟩,
  ⟨4666581,4887964⟩,
  ⟨4666182,4887581⟩,
  ⟨4665783,4887199⟩,
  ⟨4665384,4886817⟩,
  ⟨4664986,4886435⟩,
  ⟨4664588,4886053⟩,
  ⟨4664190,4885672⟩,
  ⟨4663793,4885291⟩,
  ⟨4663396,4884910⟩,
  ⟨4662999,4884530⟩,
  ⟨4662603,4884150⟩,
  ⟨4662207,4883771⟩,
  ⟨4661812,4883392⟩,
  ⟨4661417,4883013⟩,
  ⟨4661022,4882634⟩,
  ⟨4660628,4882256⟩,
  ⟨4660233,4881878⟩,
  ⟨4659840,4881501⟩,
  ⟨4659446,4881124⟩,
  ⟨4659053,4880747⟩,
  ⟨4658661,4880370⟩,
  ⟨4658268,4879994⟩,
  ⟨4657876,4879618⟩,
  ⟨4657484,4879243⟩,
  ⟨4657093,4878867⟩,
  ⟨4656702,4878493⟩,
  ⟨4656311,4878118⟩,
  ⟨4655921,4877744⟩
]

theorem screenA353500Block01024_01056 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01024 screenA353500Boundary01056 screenA353500Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 1024 screenA353500Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows01056_01088 : List CellEndpoint := [
  ⟨4655531,4877370⟩,
  ⟨4655142,4876996⟩,
  ⟨4654752,4876623⟩,
  ⟨4654363,4876250⟩,
  ⟨4653975,4875878⟩,
  ⟨4653586,4875506⟩,
  ⟨4653198,4875134⟩,
  ⟨4652811,4874762⟩,
  ⟨4652423,4874391⟩,
  ⟨4652036,4874020⟩,
  ⟨4651650,4873649⟩,
  ⟨4651264,4873279⟩,
  ⟨4650878,4872909⟩,
  ⟨4650492,4872539⟩,
  ⟨4650107,4872170⟩,
  ⟨4649722,4871801⟩,
  ⟨4649337,4871432⟩,
  ⟨4648953,4871064⟩,
  ⟨4648569,4870696⟩,
  ⟨4648185,4870328⟩,
  ⟨4647802,4869960⟩,
  ⟨4647419,4869593⟩,
  ⟨4647036,4869227⟩,
  ⟨4646654,4868860⟩,
  ⟨4646272,4868494⟩,
  ⟨4645890,4868128⟩,
  ⟨4645509,4867762⟩,
  ⟨4645128,4867397⟩,
  ⟨4644747,4867032⟩,
  ⟨4644366,4866668⟩,
  ⟨4643986,4866303⟩,
  ⟨4643607,4865939⟩
]

theorem screenA353500Block01056_01088 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01056 screenA353500Boundary01088 screenA353500Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 1056 screenA353500Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows01088_01120 : List CellEndpoint := [
  ⟨4643227,4865576⟩,
  ⟨4642848,4865212⟩,
  ⟨4642469,4864849⟩,
  ⟨4642091,4864486⟩,
  ⟨4641713,4864124⟩,
  ⟨4641335,4863762⟩,
  ⟨4640957,4863400⟩,
  ⟨4640580,4863038⟩,
  ⟨4640203,4862677⟩,
  ⟨4639827,4862316⟩,
  ⟨4639450,4861956⟩,
  ⟨4639074,4861595⟩,
  ⟨4638699,4861235⟩,
  ⟨4638323,4860876⟩,
  ⟨4637948,4860516⟩,
  ⟨4637574,4860157⟩,
  ⟨4637199,4859798⟩,
  ⟨4636825,4859440⟩,
  ⟨4636451,4859082⟩,
  ⟨4636078,4858724⟩,
  ⟨4635705,4858366⟩,
  ⟨4635332,4858009⟩,
  ⟨4634959,4857652⟩,
  ⟨4634587,4857295⟩,
  ⟨4634215,4856939⟩,
  ⟨4633844,4856582⟩,
  ⟨4633472,4856227⟩,
  ⟨4633101,4855871⟩,
  ⟨4632730,4855516⟩,
  ⟨4632360,4855161⟩,
  ⟨4631990,4854806⟩,
  ⟨4631620,4854452⟩
]

theorem screenA353500Block01088_01120 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01088 screenA353500Boundary01120 screenA353500Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 1088 screenA353500Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows01120_01152 : List CellEndpoint := [
  ⟨4631251,4854098⟩,
  ⟨4630882,4853744⟩,
  ⟨4630513,4853391⟩,
  ⟨4630144,4853037⟩,
  ⟨4629776,4852684⟩,
  ⟨4629408,4852332⟩,
  ⟨4629040,4851980⟩,
  ⟨4628673,4851627⟩,
  ⟨4628306,4851276⟩,
  ⟨4627939,4850924⟩,
  ⟨4627572,4850573⟩,
  ⟨4627206,4850222⟩,
  ⟨4626840,4849872⟩,
  ⟨4626475,4849521⟩,
  ⟨4626109,4849171⟩,
  ⟨4625744,4848822⟩,
  ⟨4625380,4848472⟩,
  ⟨4625015,4848123⟩,
  ⟨4624651,4847774⟩,
  ⟨4624287,4847425⟩,
  ⟨4623924,4847077⟩,
  ⟨4623560,4846729⟩,
  ⟨4623198,4846381⟩,
  ⟨4622835,4846034⟩,
  ⟨4622472,4845687⟩,
  ⟨4622110,4845340⟩,
  ⟨4621749,4844993⟩,
  ⟨4621387,4844647⟩,
  ⟨4621026,4844301⟩,
  ⟨4620665,4843955⟩,
  ⟨4620304,4843609⟩,
  ⟨4619944,4843264⟩
]

theorem screenA353500Block01120_01152 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01120 screenA353500Boundary01152 screenA353500Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 1120 screenA353500Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows01152_01184 : List CellEndpoint := [
  ⟨4619584,4842919⟩,
  ⟨4619224,4842574⟩,
  ⟨4618865,4842230⟩,
  ⟨4618505,4841886⟩,
  ⟨4618146,4841542⟩,
  ⟨4617788,4841198⟩,
  ⟨4617429,4840855⟩,
  ⟨4617071,4840512⟩,
  ⟨4616714,4840169⟩,
  ⟨4616356,4839827⟩,
  ⟨4615999,4839485⟩,
  ⟨4615642,4839143⟩,
  ⟨4615285,4838801⟩,
  ⟨4614929,4838459⟩,
  ⟨4614573,4838118⟩,
  ⟨4614217,4837777⟩,
  ⟨4613861,4837437⟩,
  ⟨4613506,4837097⟩,
  ⟨4613151,4836757⟩,
  ⟨4612796,4836417⟩,
  ⟨4612442,4836077⟩,
  ⟨4612088,4835738⟩,
  ⟨4611734,4835399⟩,
  ⟨4611380,4835060⟩,
  ⟨4611027,4834722⟩,
  ⟨4610674,4834384⟩,
  ⟨4610321,4834046⟩,
  ⟨4609969,4833708⟩,
  ⟨4609616,4833371⟩,
  ⟨4609265,4833033⟩,
  ⟨4608913,4832697⟩,
  ⟨4608561,4832360⟩
]

theorem screenA353500Block01152_01184 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01152 screenA353500Boundary01184 screenA353500Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 1152 screenA353500Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows01184_01216 : List CellEndpoint := [
  ⟨4608210,4832024⟩,
  ⟨4607859,4831688⟩,
  ⟨4607509,4831352⟩,
  ⟨4607159,4831016⟩,
  ⟨4606808,4830681⟩,
  ⟨4606459,4830346⟩,
  ⟨4606109,4830011⟩,
  ⟨4605760,4829677⟩,
  ⟨4605411,4829342⟩,
  ⟨4605062,4829008⟩,
  ⟨4604714,4828675⟩,
  ⟨4604366,4828341⟩,
  ⟨4604018,4828008⟩,
  ⟨4603670,4827675⟩,
  ⟨4603323,4827342⟩,
  ⟨4602976,4827010⟩,
  ⟨4602629,4826678⟩,
  ⟨4602282,4826346⟩,
  ⟨4601936,4826014⟩,
  ⟨4601590,4825682⟩,
  ⟨4601244,4825351⟩,
  ⟨4600898,4825020⟩,
  ⟨4600553,4824690⟩,
  ⟨4600208,4824359⟩,
  ⟨4599863,4824029⟩,
  ⟨4599519,4823699⟩,
  ⟨4599175,4823370⟩,
  ⟨4598831,4823040⟩,
  ⟨4598487,4822711⟩,
  ⟨4598144,4822382⟩,
  ⟨4597800,4822053⟩,
  ⟨4597458,4821725⟩
]

theorem screenA353500Block01184_01216 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01184 screenA353500Boundary01216 screenA353500Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 1184 screenA353500Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows01216_01248 : List CellEndpoint := [
  ⟨4597115,4821397⟩,
  ⟨4596772,4821069⟩,
  ⟨4596430,4820741⟩,
  ⟨4596088,4820414⟩,
  ⟨4595747,4820087⟩,
  ⟨4595405,4819760⟩,
  ⟨4595064,4819433⟩,
  ⟨4594723,4819107⟩,
  ⟨4594383,4818780⟩,
  ⟨4594042,4818455⟩,
  ⟨4593702,4818129⟩,
  ⟨4593363,4817803⟩,
  ⟨4593023,4817478⟩,
  ⟨4592684,4817153⟩,
  ⟨4592345,4816829⟩,
  ⟨4592006,4816504⟩,
  ⟨4591667,4816180⟩,
  ⟨4591329,4815856⟩,
  ⟨4590991,4815532⟩,
  ⟨4590653,4815209⟩,
  ⟨4590315,4814885⟩,
  ⟨4589978,4814562⟩,
  ⟨4589641,4814240⟩,
  ⟨4589304,4813917⟩,
  ⟨4588967,4813595⟩,
  ⟨4588631,4813273⟩,
  ⟨4588295,4812951⟩,
  ⟨4587959,4812629⟩,
  ⟨4587624,4812308⟩,
  ⟨4587288,4811987⟩,
  ⟨4586953,4811666⟩,
  ⟨4586618,4811345⟩
]

theorem screenA353500Block01216_01248 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01216 screenA353500Boundary01248 screenA353500Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 1216 screenA353500Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows01248_01280 : List CellEndpoint := [
  ⟨4586284,4811025⟩,
  ⟨4585949,4810705⟩,
  ⟨4585615,4810385⟩,
  ⟨4585281,4810065⟩,
  ⟨4584948,4809746⟩,
  ⟨4584614,4809427⟩,
  ⟨4584281,4809108⟩,
  ⟨4583948,4808789⟩,
  ⟨4583616,4808471⟩,
  ⟨4583283,4808152⟩,
  ⟨4582951,4807834⟩,
  ⟨4582619,4807516⟩,
  ⟨4582287,4807199⟩,
  ⟨4581956,4806882⟩,
  ⟨4581625,4806564⟩,
  ⟨4581294,4806248⟩,
  ⟨4580963,4805931⟩,
  ⟨4580633,4805615⟩,
  ⟨4580302,4805298⟩,
  ⟨4579972,4804982⟩,
  ⟨4579643,4804667⟩,
  ⟨4579313,4804351⟩,
  ⟨4578984,4804036⟩,
  ⟨4578655,4803721⟩,
  ⟨4578326,4803406⟩,
  ⟨4577997,4803092⟩,
  ⟨4577669,4802777⟩,
  ⟨4577341,4802463⟩,
  ⟨4577013,4802149⟩,
  ⟨4576685,4801836⟩,
  ⟨4576358,4801522⟩,
  ⟨4576031,4801209⟩
]

theorem screenA353500Block01248_01280 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01248 screenA353500Boundary01280 screenA353500Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 1248 screenA353500Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows01280_01312 : List CellEndpoint := [
  ⟨4575704,4800896⟩,
  ⟨4575377,4800583⟩,
  ⟨4575051,4800271⟩,
  ⟨4574724,4799958⟩,
  ⟨4574398,4799646⟩,
  ⟨4574073,4799334⟩,
  ⟨4573747,4799023⟩,
  ⟨4573422,4798711⟩,
  ⟨4573097,4798400⟩,
  ⟨4572772,4798089⟩,
  ⟨4572447,4797779⟩,
  ⟨4572123,4797468⟩,
  ⟨4571799,4797158⟩,
  ⟨4571475,4796848⟩,
  ⟨4571151,4796538⟩,
  ⟨4570827,4796228⟩,
  ⟨4570504,4795919⟩,
  ⟨4570181,4795610⟩,
  ⟨4569858,4795301⟩,
  ⟨4569536,4794992⟩,
  ⟨4569214,4794683⟩,
  ⟨4568891,4794375⟩,
  ⟨4568570,4794067⟩,
  ⟨4568248,4793759⟩,
  ⟨4567926,4793451⟩,
  ⟨4567605,4793144⟩,
  ⟨4567284,4792837⟩,
  ⟨4566963,4792530⟩,
  ⟨4566643,4792223⟩,
  ⟨4566323,4791916⟩,
  ⟨4566003,4791610⟩,
  ⟨4565683,4791304⟩
]

theorem screenA353500Block01280_01312 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01280 screenA353500Boundary01312 screenA353500Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 1280 screenA353500Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows01312_01344 : List CellEndpoint := [
  ⟨4565363,4790998⟩,
  ⟨4565044,4790692⟩,
  ⟨4564724,4790387⟩,
  ⟨4564406,4790081⟩,
  ⟨4564087,4789776⟩,
  ⟨4563768,4789471⟩,
  ⟨4563450,4789167⟩,
  ⟨4563132,4788862⟩,
  ⟨4562814,4788558⟩,
  ⟨4562496,4788254⟩,
  ⟨4562179,4787950⟩,
  ⟨4561862,4787647⟩,
  ⟨4561545,4787343⟩,
  ⟨4561228,4787040⟩,
  ⟨4560911,4786737⟩,
  ⟨4560595,4786435⟩,
  ⟨4560279,4786132⟩,
  ⟨4559963,4785830⟩,
  ⟨4559647,4785528⟩,
  ⟨4559332,4785226⟩,
  ⟨4559017,4784924⟩,
  ⟨4558702,4784623⟩,
  ⟨4558387,4784321⟩,
  ⟨4558072,4784020⟩,
  ⟨4557758,4783719⟩,
  ⟨4557444,4783419⟩,
  ⟨4557130,4783118⟩,
  ⟨4556816,4782818⟩,
  ⟨4556503,4782518⟩,
  ⟨4556189,4782218⟩,
  ⟨4555876,4781919⟩,
  ⟨4555563,4781619⟩
]

theorem screenA353500Block01312_01344 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01312 screenA353500Boundary01344 screenA353500Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 1312 screenA353500Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows01344_01376 : List CellEndpoint := [
  ⟨4555251,4781320⟩,
  ⟨4554938,4781021⟩,
  ⟨4554626,4780722⟩,
  ⟨4554314,4780424⟩,
  ⟨4554002,4780125⟩,
  ⟨4553690,4779827⟩,
  ⟨4553379,4779529⟩,
  ⟨4553068,4779231⟩,
  ⟨4552757,4778934⟩,
  ⟨4552446,4778636⟩,
  ⟨4552136,4778339⟩,
  ⟨4551825,4778042⟩,
  ⟨4551515,4777745⟩,
  ⟨4551205,4777449⟩,
  ⟨4550895,4777153⟩,
  ⟨4550586,4776856⟩,
  ⟨4550277,4776560⟩,
  ⟨4549968,4776265⟩,
  ⟨4549659,4775969⟩,
  ⟨4549350,4775674⟩,
  ⟨4549042,4775379⟩,
  ⟨4548733,4775084⟩,
  ⟨4548425,4774789⟩,
  ⟨4548117,4774494⟩,
  ⟨4547810,4774200⟩,
  ⟨4547502,4773906⟩,
  ⟨4547195,4773612⟩,
  ⟨4546888,4773318⟩,
  ⟨4546581,4773025⟩,
  ⟨4546275,4772731⟩,
  ⟨4545968,4772438⟩,
  ⟨4545662,4772145⟩
]

theorem screenA353500Block01344_01376 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01344 screenA353500Boundary01376 screenA353500Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 1344 screenA353500Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows01376_01408 : List CellEndpoint := [
  ⟨4545356,4771852⟩,
  ⟨4545050,4771560⟩,
  ⟨4544744,4771267⟩,
  ⟨4544439,4770975⟩,
  ⟨4544134,4770683⟩,
  ⟨4543829,4770391⟩,
  ⟨4543524,4770100⟩,
  ⟨4543220,4769808⟩,
  ⟨4542915,4769517⟩,
  ⟨4542611,4769226⟩,
  ⟨4542307,4768935⟩,
  ⟨4542003,4768645⟩,
  ⟨4541700,4768354⟩,
  ⟨4541396,4768064⟩,
  ⟨4541093,4767774⟩,
  ⟨4540790,4767484⟩,
  ⟨4540487,4767194⟩,
  ⟨4540185,4766905⟩,
  ⟨4539882,4766615⟩,
  ⟨4539580,4766326⟩,
  ⟨4539278,4766037⟩,
  ⟨4538976,4765749⟩,
  ⟨4538675,4765460⟩,
  ⟨4538373,4765172⟩,
  ⟨4538072,4764884⟩,
  ⟨4537771,4764596⟩,
  ⟨4537470,4764308⟩,
  ⟨4537170,4764020⟩,
  ⟨4536869,4763733⟩,
  ⟨4536569,4763446⟩,
  ⟨4536269,4763159⟩,
  ⟨4535969,4762872⟩
]

theorem screenA353500Block01376_01408 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01376 screenA353500Boundary01408 screenA353500Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 1376 screenA353500Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows01408_01440 : List CellEndpoint := [
  ⟨4535669,4762585⟩,
  ⟨4535370,4762299⟩,
  ⟨4535071,4762013⟩,
  ⟨4534772,4761727⟩,
  ⟨4534473,4761441⟩,
  ⟨4534174,4761155⟩,
  ⟨4533876,4760869⟩,
  ⟨4533577,4760584⟩,
  ⟨4533279,4760299⟩,
  ⟨4532981,4760014⟩,
  ⟨4532684,4759729⟩,
  ⟨4532386,4759445⟩,
  ⟨4532089,4759160⟩,
  ⟨4531792,4758876⟩,
  ⟨4531495,4758592⟩,
  ⟨4531198,4758308⟩,
  ⟨4530901,4758024⟩,
  ⟨4530605,4757741⟩,
  ⟨4530309,4757458⟩,
  ⟨4530013,4757175⟩,
  ⟨4529717,4756892⟩,
  ⟨4529421,4756609⟩,
  ⟨4529126,4756326⟩,
  ⟨4528831,4756044⟩,
  ⟨4528536,4755762⟩,
  ⟨4528241,4755480⟩,
  ⟨4527946,4755198⟩,
  ⟨4527652,4754916⟩,
  ⟨4527357,4754635⟩,
  ⟨4527063,4754353⟩,
  ⟨4526769,4754072⟩,
  ⟨4526475,4753791⟩
]

theorem screenA353500Block01408_01440 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01408 screenA353500Boundary01440 screenA353500Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 1408 screenA353500Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows01440_01472 : List CellEndpoint := [
  ⟨4526182,4753511⟩,
  ⟨4525889,4753230⟩,
  ⟨4525595,4752950⟩,
  ⟨4525302,4752669⟩,
  ⟨4525010,4752389⟩,
  ⟨4524717,4752109⟩,
  ⟨4524424,4751830⟩,
  ⟨4524132,4751550⟩,
  ⟨4523840,4751271⟩,
  ⟨4523548,4750992⟩,
  ⟨4523257,4750713⟩,
  ⟨4522965,4750434⟩,
  ⟨4522674,4750155⟩,
  ⟨4522383,4749877⟩,
  ⟨4522092,4749599⟩,
  ⟨4521801,4749320⟩,
  ⟨4521510,4749043⟩,
  ⟨4521220,4748765⟩,
  ⟨4520929,4748487⟩,
  ⟨4520639,4748210⟩,
  ⟨4520350,4747933⟩,
  ⟨4520060,4747656⟩,
  ⟨4519770,4747379⟩,
  ⟨4519481,4747102⟩,
  ⟨4519192,4746826⟩,
  ⟨4518903,4746549⟩,
  ⟨4518614,4746273⟩,
  ⟨4518325,4745997⟩,
  ⟨4518037,4745721⟩,
  ⟨4517749,4745446⟩,
  ⟨4517461,4745170⟩,
  ⟨4517173,4744895⟩
]

theorem screenA353500Block01440_01472 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01440 screenA353500Boundary01472 screenA353500Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 1440 screenA353500Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows01472_01504 : List CellEndpoint := [
  ⟨4516885,4744620⟩,
  ⟨4516598,4744345⟩,
  ⟨4516310,4744070⟩,
  ⟨4516023,4743795⟩,
  ⟨4515736,4743521⟩,
  ⟨4515449,4743246⟩,
  ⟨4515162,4742972⟩,
  ⟨4514876,4742698⟩,
  ⟨4514590,4742425⟩,
  ⟨4514304,4742151⟩,
  ⟨4514018,4741878⟩,
  ⟨4513732,4741604⟩,
  ⟨4513446,4741331⟩,
  ⟨4513161,4741058⟩,
  ⟨4512876,4740786⟩,
  ⟨4512591,4740513⟩,
  ⟨4512306,4740241⟩,
  ⟨4512021,4739968⟩,
  ⟨4511736,4739696⟩,
  ⟨4511452,4739424⟩,
  ⟨4511168,4739153⟩,
  ⟨4510884,4738881⟩,
  ⟨4510600,4738610⟩,
  ⟨4510316,4738339⟩,
  ⟨4510033,4738067⟩,
  ⟨4509749,4737797⟩,
  ⟨4509466,4737526⟩,
  ⟨4509183,4737255⟩,
  ⟨4508901,4736985⟩,
  ⟨4508618,4736715⟩,
  ⟨4508335,4736445⟩,
  ⟨4508053,4736175⟩
]

theorem screenA353500Block01472_01504 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01472 screenA353500Boundary01504 screenA353500Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 1472 screenA353500Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows01504_01536 : List CellEndpoint := [
  ⟨4507771,4735905⟩,
  ⟨4507489,4735635⟩,
  ⟨4507207,4735366⟩,
  ⟨4506926,4735097⟩,
  ⟨4506644,4734828⟩,
  ⟨4506363,4734559⟩,
  ⟨4506082,4734290⟩,
  ⟨4505801,4734021⟩,
  ⟨4505520,4733753⟩,
  ⟨4505240,4733485⟩,
  ⟨4504959,4733217⟩,
  ⟨4504679,4732949⟩,
  ⟨4504399,4732681⟩,
  ⟨4504119,4732413⟩,
  ⟨4503839,4732146⟩,
  ⟨4503560,4731879⟩,
  ⟨4503280,4731611⟩,
  ⟨4503001,4731344⟩,
  ⟨4502722,4731078⟩,
  ⟨4502443,4730811⟩,
  ⟨4502164,4730545⟩,
  ⟨4501886,4730278⟩,
  ⟨4501607,4730012⟩,
  ⟨4501329,4729746⟩,
  ⟨4501051,4729480⟩,
  ⟨4500773,4729215⟩,
  ⟨4500495,4728949⟩,
  ⟨4500218,4728684⟩,
  ⟨4499940,4728419⟩,
  ⟨4499663,4728153⟩,
  ⟨4499386,4727889⟩,
  ⟨4499109,4727624⟩
]

theorem screenA353500Block01504_01536 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01504 screenA353500Boundary01536 screenA353500Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 1504 screenA353500Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows01024_01088 : List CellEndpoint := screenA353500Rows01024_01056++screenA353500Rows01056_01088
theorem screenA353500Block01024_01088 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01024 screenA353500Boundary01088 screenA353500Rows01024_01088 :=
  screenA353500Block01024_01056.append screenA353500Block01056_01088

def screenA353500Rows01088_01152 : List CellEndpoint := screenA353500Rows01088_01120++screenA353500Rows01120_01152
theorem screenA353500Block01088_01152 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01088 screenA353500Boundary01152 screenA353500Rows01088_01152 :=
  screenA353500Block01088_01120.append screenA353500Block01120_01152

def screenA353500Rows01024_01152 : List CellEndpoint := screenA353500Rows01024_01088++screenA353500Rows01088_01152
theorem screenA353500Block01024_01152 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01024 screenA353500Boundary01152 screenA353500Rows01024_01152 :=
  screenA353500Block01024_01088.append screenA353500Block01088_01152

def screenA353500Rows01152_01216 : List CellEndpoint := screenA353500Rows01152_01184++screenA353500Rows01184_01216
theorem screenA353500Block01152_01216 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01152 screenA353500Boundary01216 screenA353500Rows01152_01216 :=
  screenA353500Block01152_01184.append screenA353500Block01184_01216

def screenA353500Rows01216_01280 : List CellEndpoint := screenA353500Rows01216_01248++screenA353500Rows01248_01280
theorem screenA353500Block01216_01280 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01216 screenA353500Boundary01280 screenA353500Rows01216_01280 :=
  screenA353500Block01216_01248.append screenA353500Block01248_01280

def screenA353500Rows01152_01280 : List CellEndpoint := screenA353500Rows01152_01216++screenA353500Rows01216_01280
theorem screenA353500Block01152_01280 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01152 screenA353500Boundary01280 screenA353500Rows01152_01280 :=
  screenA353500Block01152_01216.append screenA353500Block01216_01280

def screenA353500Rows01024_01280 : List CellEndpoint := screenA353500Rows01024_01152++screenA353500Rows01152_01280
theorem screenA353500Block01024_01280 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01024 screenA353500Boundary01280 screenA353500Rows01024_01280 :=
  screenA353500Block01024_01152.append screenA353500Block01152_01280

def screenA353500Rows01280_01344 : List CellEndpoint := screenA353500Rows01280_01312++screenA353500Rows01312_01344
theorem screenA353500Block01280_01344 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01280 screenA353500Boundary01344 screenA353500Rows01280_01344 :=
  screenA353500Block01280_01312.append screenA353500Block01312_01344

def screenA353500Rows01344_01408 : List CellEndpoint := screenA353500Rows01344_01376++screenA353500Rows01376_01408
theorem screenA353500Block01344_01408 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01344 screenA353500Boundary01408 screenA353500Rows01344_01408 :=
  screenA353500Block01344_01376.append screenA353500Block01376_01408

def screenA353500Rows01280_01408 : List CellEndpoint := screenA353500Rows01280_01344++screenA353500Rows01344_01408
theorem screenA353500Block01280_01408 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01280 screenA353500Boundary01408 screenA353500Rows01280_01408 :=
  screenA353500Block01280_01344.append screenA353500Block01344_01408

def screenA353500Rows01408_01472 : List CellEndpoint := screenA353500Rows01408_01440++screenA353500Rows01440_01472
theorem screenA353500Block01408_01472 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01408 screenA353500Boundary01472 screenA353500Rows01408_01472 :=
  screenA353500Block01408_01440.append screenA353500Block01440_01472

def screenA353500Rows01472_01536 : List CellEndpoint := screenA353500Rows01472_01504++screenA353500Rows01504_01536
theorem screenA353500Block01472_01536 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01472 screenA353500Boundary01536 screenA353500Rows01472_01536 :=
  screenA353500Block01472_01504.append screenA353500Block01504_01536

def screenA353500Rows01408_01536 : List CellEndpoint := screenA353500Rows01408_01472++screenA353500Rows01472_01536
theorem screenA353500Block01408_01536 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01408 screenA353500Boundary01536 screenA353500Rows01408_01536 :=
  screenA353500Block01408_01472.append screenA353500Block01472_01536

def screenA353500Rows01280_01536 : List CellEndpoint := screenA353500Rows01280_01408++screenA353500Rows01408_01536
theorem screenA353500Block01280_01536 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01280 screenA353500Boundary01536 screenA353500Rows01280_01536 :=
  screenA353500Block01280_01408.append screenA353500Block01408_01536

def screenA353500Rows01024_01536 : List CellEndpoint := screenA353500Rows01024_01280++screenA353500Rows01280_01536
theorem screenA353500Block01024_01536 : GridCertificateBlock screenA353500Parameters screenA353500Boundary01024 screenA353500Boundary01536 screenA353500Rows01024_01536 :=
  screenA353500Block01024_01280.append screenA353500Block01280_01536

end V8.RealModel.ScreenGrid
