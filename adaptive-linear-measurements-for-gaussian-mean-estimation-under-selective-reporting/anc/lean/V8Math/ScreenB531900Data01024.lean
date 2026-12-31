import V8Math.ScreenB531900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridScaledChecks

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB531900Rows01024_01056 : List CellEndpoint := [
  ⟨4757919,4975525⟩,
  ⟨4757525,4975147⟩,
  ⟨4757132,4974769⟩,
  ⟨4756739,4974391⟩,
  ⟨4756346,4974014⟩,
  ⟨4755954,4973637⟩,
  ⟨4755562,4973261⟩,
  ⟨4755170,4972885⟩,
  ⟨4754779,4972509⟩,
  ⟨4754388,4972134⟩,
  ⟨4753997,4971759⟩,
  ⟨4753607,4971384⟩,
  ⟨4753217,4971010⟩,
  ⟨4752827,4970635⟩,
  ⟨4752438,4970262⟩,
  ⟨4752049,4969888⟩,
  ⟨4751660,4969515⟩,
  ⟨4751272,4969143⟩,
  ⟨4750884,4968770⟩,
  ⟨4750497,4968398⟩,
  ⟨4750110,4968026⟩,
  ⟨4749723,4967655⟩,
  ⟨4749336,4967284⟩,
  ⟨4748950,4966913⟩,
  ⟨4748564,4966543⟩,
  ⟨4748179,4966173⟩,
  ⟨4747794,4965803⟩,
  ⟨4747409,4965433⟩,
  ⟨4747024,4965064⟩,
  ⟨4746640,4964695⟩,
  ⟨4746256,4964327⟩,
  ⟨4745873,4963959⟩
]

theorem screenB531900Block01024_01056 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01024 screenB531900Boundary01056 screenB531900Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 1024 screenB531900Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows01056_01088 : List CellEndpoint := [
  ⟨4745490,4963591⟩,
  ⟨4745107,4963223⟩,
  ⟨4744725,4962856⟩,
  ⟨4744342,4962489⟩,
  ⟨4743961,4962123⟩,
  ⟨4743579,4961757⟩,
  ⟨4743198,4961391⟩,
  ⟨4742817,4961025⟩,
  ⟨4742437,4960660⟩,
  ⟨4742056,4960295⟩,
  ⟨4741677,4959930⟩,
  ⟨4741297,4959566⟩,
  ⟨4740918,4959202⟩,
  ⟨4740539,4958838⟩,
  ⟨4740161,4958475⟩,
  ⟨4739782,4958112⟩,
  ⟨4739405,4957749⟩,
  ⟨4739027,4957387⟩,
  ⟨4738650,4957025⟩,
  ⟨4738273,4956663⟩,
  ⟨4737896,4956301⟩,
  ⟨4737520,4955940⟩,
  ⟨4737144,4955579⟩,
  ⟨4736768,4955219⟩,
  ⟨4736393,4954859⟩,
  ⟨4736018,4954499⟩,
  ⟨4735644,4954139⟩,
  ⟨4735269,4953780⟩,
  ⟨4734895,4953421⟩,
  ⟨4734521,4953062⟩,
  ⟨4734148,4952704⟩,
  ⟨4733775,4952346⟩
]

theorem screenB531900Block01056_01088 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01056 screenB531900Boundary01088 screenB531900Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 1056 screenB531900Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows01088_01120 : List CellEndpoint := [
  ⟨4733402,4951988⟩,
  ⟨4733030,4951630⟩,
  ⟨4732658,4951273⟩,
  ⟨4732286,4950916⟩,
  ⟨4731914,4950560⟩,
  ⟨4731543,4950203⟩,
  ⟨4731172,4949848⟩,
  ⟨4730802,4949492⟩,
  ⟨4730431,4949136⟩,
  ⟨4730062,4948781⟩,
  ⟨4729692,4948427⟩,
  ⟨4729323,4948072⟩,
  ⟨4728954,4947718⟩,
  ⟨4728585,4947364⟩,
  ⟨4728216,4947011⟩,
  ⟨4727848,4946657⟩,
  ⟨4727481,4946304⟩,
  ⟨4727113,4945952⟩,
  ⟨4726746,4945599⟩,
  ⟨4726379,4945247⟩,
  ⟨4726013,4944895⟩,
  ⟨4725646,4944544⟩,
  ⟨4725280,4944193⟩,
  ⟨4724915,4943842⟩,
  ⟨4724549,4943491⟩,
  ⟨4724184,4943141⟩,
  ⟨4723820,4942791⟩,
  ⟨4723455,4942441⟩,
  ⟨4723091,4942092⟩,
  ⟨4722727,4941743⟩,
  ⟨4722364,4941394⟩,
  ⟨4722000,4941045⟩
]

theorem screenB531900Block01088_01120 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01088 screenB531900Boundary01120 screenB531900Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 1088 screenB531900Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows01120_01152 : List CellEndpoint := [
  ⟨4721637,4940697⟩,
  ⟨4721275,4940349⟩,
  ⟨4720912,4940001⟩,
  ⟨4720550,4939654⟩,
  ⟨4720189,4939306⟩,
  ⟨4719827,4938960⟩,
  ⟨4719466,4938613⟩,
  ⟨4719105,4938267⟩,
  ⟨4718744,4937921⟩,
  ⟨4718384,4937575⟩,
  ⟨4718024,4937230⟩,
  ⟨4717665,4936884⟩,
  ⟨4717305,4936540⟩,
  ⟨4716946,4936195⟩,
  ⟨4716587,4935851⟩,
  ⟨4716229,4935507⟩,
  ⟨4715870,4935163⟩,
  ⟨4715512,4934819⟩,
  ⟨4715155,4934476⟩,
  ⟨4714797,4934133⟩,
  ⟨4714440,4933791⟩,
  ⟨4714084,4933448⟩,
  ⟨4713727,4933106⟩,
  ⟨4713371,4932765⟩,
  ⟨4713015,4932423⟩,
  ⟨4712659,4932082⟩,
  ⟨4712304,4931741⟩,
  ⟨4711949,4931400⟩,
  ⟨4711594,4931060⟩,
  ⟨4711239,4930720⟩,
  ⟨4710885,4930380⟩,
  ⟨4710531,4930040⟩
]

theorem screenB531900Block01120_01152 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01120 screenB531900Boundary01152 screenB531900Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 1120 screenB531900Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows01152_01184 : List CellEndpoint := [
  ⟨4710178,4929701⟩,
  ⟨4709824,4929362⟩,
  ⟨4709471,4929023⟩,
  ⟨4709118,4928684⟩,
  ⟨4708766,4928346⟩,
  ⟨4708414,4928008⟩,
  ⟨4708062,4927671⟩,
  ⟨4707710,4927333⟩,
  ⟨4707358,4926996⟩,
  ⟨4707007,4926659⟩,
  ⟨4706656,4926323⟩,
  ⟨4706306,4925986⟩,
  ⟨4705956,4925650⟩,
  ⟨4705605,4925314⟩,
  ⟨4705256,4924979⟩,
  ⟨4704906,4924643⟩,
  ⟨4704557,4924308⟩,
  ⟨4704208,4923974⟩,
  ⟨4703859,4923639⟩,
  ⟨4703511,4923305⟩,
  ⟨4703163,4922971⟩,
  ⟨4702815,4922637⟩,
  ⟨4702468,4922304⟩,
  ⟨4702120,4921971⟩,
  ⟨4701773,4921638⟩,
  ⟨4701426,4921305⟩,
  ⟨4701080,4920973⟩,
  ⟨4700734,4920641⟩,
  ⟨4700388,4920309⟩,
  ⟨4700042,4919977⟩,
  ⟨4699697,4919646⟩,
  ⟨4699352,4919315⟩
]

theorem screenB531900Block01152_01184 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01152 screenB531900Boundary01184 screenB531900Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 1152 screenB531900Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows01184_01216 : List CellEndpoint := [
  ⟨4699007,4918984⟩,
  ⟨4698662,4918654⟩,
  ⟨4698318,4918323⟩,
  ⟨4697974,4917993⟩,
  ⟨4697630,4917663⟩,
  ⟨4697286,4917334⟩,
  ⟨4696943,4917005⟩,
  ⟨4696600,4916676⟩,
  ⟨4696257,4916347⟩,
  ⟨4695915,4916018⟩,
  ⟨4695573,4915690⟩,
  ⟨4695231,4915362⟩,
  ⟨4694889,4915034⟩,
  ⟨4694548,4914707⟩,
  ⟨4694207,4914380⟩,
  ⟨4693866,4914053⟩,
  ⟨4693525,4913726⟩,
  ⟨4693185,4913400⟩,
  ⟨4692845,4913073⟩,
  ⟨4692505,4912747⟩,
  ⟨4692165,4912422⟩,
  ⟨4691826,4912096⟩,
  ⟨4691487,4911771⟩,
  ⟨4691148,4911446⟩,
  ⟨4690809,4911121⟩,
  ⟨4690471,4910797⟩,
  ⟨4690133,4910473⟩,
  ⟨4689795,4910149⟩,
  ⟨4689458,4909825⟩,
  ⟨4689120,4909501⟩,
  ⟨4688783,4909178⟩,
  ⟨4688446,4908855⟩
]

theorem screenB531900Block01184_01216 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01184 screenB531900Boundary01216 screenB531900Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 1184 screenB531900Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows01216_01248 : List CellEndpoint := [
  ⟨4688110,4908532⟩,
  ⟨4687774,4908210⟩,
  ⟨4687438,4907888⟩,
  ⟨4687102,4907566⟩,
  ⟨4686766,4907244⟩,
  ⟨4686431,4906922⟩,
  ⟨4686096,4906601⟩,
  ⟨4685761,4906280⟩,
  ⟨4685427,4905959⟩,
  ⟨4685093,4905639⟩,
  ⟨4684759,4905318⟩,
  ⟨4684425,4904998⟩,
  ⟨4684091,4904679⟩,
  ⟨4683758,4904359⟩,
  ⟨4683425,4904040⟩,
  ⟨4683093,4903721⟩,
  ⟨4682760,4903402⟩,
  ⟨4682428,4903083⟩,
  ⟨4682096,4902765⟩,
  ⟨4681764,4902447⟩,
  ⟨4681432,4902129⟩,
  ⟨4681101,4901811⟩,
  ⟨4680770,4901494⟩,
  ⟨4680439,4901176⟩,
  ⟨4680109,4900859⟩,
  ⟨4679779,4900543⟩,
  ⟨4679449,4900226⟩,
  ⟨4679119,4899910⟩,
  ⟨4678789,4899594⟩,
  ⟨4678460,4899278⟩,
  ⟨4678131,4898963⟩,
  ⟨4677802,4898647⟩
]

theorem screenB531900Block01216_01248 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01216 screenB531900Boundary01248 screenB531900Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 1216 screenB531900Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows01248_01280 : List CellEndpoint := [
  ⟨4677473,4898332⟩,
  ⟨4677145,4898017⟩,
  ⟨4676817,4897703⟩,
  ⟨4676489,4897388⟩,
  ⟨4676162,4897074⟩,
  ⟨4675834,4896760⟩,
  ⟨4675507,4896447⟩,
  ⟨4675180,4896133⟩,
  ⟨4674853,4895820⟩,
  ⟨4674527,4895507⟩,
  ⟨4674201,4895194⟩,
  ⟨4673875,4894882⟩,
  ⟨4673549,4894569⟩,
  ⟨4673224,4894257⟩,
  ⟨4672899,4893946⟩,
  ⟨4672574,4893634⟩,
  ⟨4672249,4893323⟩,
  ⟨4671924,4893011⟩,
  ⟨4671600,4892701⟩,
  ⟨4671276,4892390⟩,
  ⟨4670952,4892079⟩,
  ⟨4670629,4891769⟩,
  ⟨4670305,4891459⟩,
  ⟨4669982,4891149⟩,
  ⟨4669659,4890840⟩,
  ⟨4669337,4890530⟩,
  ⟨4669014,4890221⟩,
  ⟨4668692,4889912⟩,
  ⟨4668370,4889604⟩,
  ⟨4668048,4889295⟩,
  ⟨4667727,4888987⟩,
  ⟨4667405,4888679⟩
]

theorem screenB531900Block01248_01280 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01248 screenB531900Boundary01280 screenB531900Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 1248 screenB531900Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows01280_01312 : List CellEndpoint := [
  ⟨4667084,4888371⟩,
  ⟨4666764,4888064⟩,
  ⟨4666443,4887756⟩,
  ⟨4666123,4887449⟩,
  ⟨4665803,4887142⟩,
  ⟨4665483,4886836⟩,
  ⟨4665163,4886529⟩,
  ⟨4664844,4886223⟩,
  ⟨4664524,4885917⟩,
  ⟨4664206,4885611⟩,
  ⟨4663887,4885306⟩,
  ⟨4663568,4885000⟩,
  ⟨4663250,4884695⟩,
  ⟨4662932,4884390⟩,
  ⟨4662614,4884086⟩,
  ⟨4662296,4883781⟩,
  ⟨4661979,4883477⟩,
  ⟨4661662,4883173⟩,
  ⟨4661345,4882869⟩,
  ⟨4661028,4882565⟩,
  ⟨4660712,4882262⟩,
  ⟨4660395,4881959⟩,
  ⟨4660079,4881656⟩,
  ⟨4659764,4881353⟩,
  ⟨4659448,4881051⟩,
  ⟨4659133,4880748⟩,
  ⟨4658817,4880446⟩,
  ⟨4658503,4880144⟩,
  ⟨4658188,4879843⟩,
  ⟨4657873,4879541⟩,
  ⟨4657559,4879240⟩,
  ⟨4657245,4878939⟩
]

theorem screenB531900Block01280_01312 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01280 screenB531900Boundary01312 screenB531900Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 1280 screenB531900Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows01312_01344 : List CellEndpoint := [
  ⟨4656931,4878638⟩,
  ⟨4656618,4878337⟩,
  ⟨4656304,4878037⟩,
  ⟨4655991,4877737⟩,
  ⟨4655678,4877437⟩,
  ⟨4655365,4877137⟩,
  ⟨4655053,4876838⟩,
  ⟨4654740,4876538⟩,
  ⟨4654428,4876239⟩,
  ⟨4654117,4875940⟩,
  ⟨4653805,4875641⟩,
  ⟨4653493,4875343⟩,
  ⟨4653182,4875045⟩,
  ⟨4652871,4874747⟩,
  ⟨4652560,4874449⟩,
  ⟨4652250,4874151⟩,
  ⟨4651939,4873854⟩,
  ⟨4651629,4873556⟩,
  ⟨4651319,4873259⟩,
  ⟨4651010,4872962⟩,
  ⟨4650700,4872666⟩,
  ⟨4650391,4872369⟩,
  ⟨4650082,4872073⟩,
  ⟨4649773,4871777⟩,
  ⟨4649464,4871481⟩,
  ⟨4649156,4871186⟩,
  ⟨4648848,4870890⟩,
  ⟨4648540,4870595⟩,
  ⟨4648232,4870300⟩,
  ⟨4647924,4870005⟩,
  ⟨4647617,4869711⟩,
  ⟨4647310,4869416⟩
]

theorem screenB531900Block01312_01344 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01312 screenB531900Boundary01344 screenB531900Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 1312 screenB531900Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows01344_01376 : List CellEndpoint := [
  ⟨4647003,4869122⟩,
  ⟨4646696,4868828⟩,
  ⟨4646389,4868534⟩,
  ⟨4646083,4868241⟩,
  ⟨4645777,4867947⟩,
  ⟨4645471,4867654⟩,
  ⟨4645165,4867361⟩,
  ⟨4644860,4867068⟩,
  ⟨4644554,4866776⟩,
  ⟨4644249,4866483⟩,
  ⟨4643944,4866191⟩,
  ⟨4643640,4865899⟩,
  ⟨4643335,4865607⟩,
  ⟨4643031,4865316⟩,
  ⟨4642727,4865024⟩,
  ⟨4642423,4864733⟩,
  ⟨4642119,4864442⟩,
  ⟨4641816,4864151⟩,
  ⟨4641513,4863861⟩,
  ⟨4641210,4863570⟩,
  ⟨4640907,4863280⟩,
  ⟨4640604,4862990⟩,
  ⟨4640302,4862700⟩,
  ⟨4640000,4862411⟩,
  ⟨4639698,4862121⟩,
  ⟨4639396,4861832⟩,
  ⟨4639094,4861543⟩,
  ⟨4638793,4861254⟩,
  ⟨4638491,4860966⟩,
  ⟨4638190,4860677⟩,
  ⟨4637890,4860389⟩,
  ⟨4637589,4860101⟩
]

theorem screenB531900Block01344_01376 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01344 screenB531900Boundary01376 screenB531900Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 1344 screenB531900Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows01376_01408 : List CellEndpoint := [
  ⟨4637289,4859813⟩,
  ⟨4636988,4859525⟩,
  ⟨4636688,4859238⟩,
  ⟨4636389,4858951⟩,
  ⟨4636089,4858664⟩,
  ⟨4635790,4858377⟩,
  ⟨4635490,4858090⟩,
  ⟨4635191,4857803⟩,
  ⟨4634893,4857517⟩,
  ⟨4634594,4857231⟩,
  ⟨4634295,4856945⟩,
  ⟨4633997,4856659⟩,
  ⟨4633699,4856374⟩,
  ⟨4633401,4856088⟩,
  ⟨4633104,4855803⟩,
  ⟨4632806,4855518⟩,
  ⟨4632509,4855233⟩,
  ⟨4632212,4854949⟩,
  ⟨4631915,4854664⟩,
  ⟨4631618,4854380⟩,
  ⟨4631322,4854096⟩,
  ⟨4631026,4853812⟩,
  ⟨4630730,4853529⟩,
  ⟨4630434,4853245⟩,
  ⟨4630138,4852962⟩,
  ⟨4629843,4852679⟩,
  ⟨4629547,4852396⟩,
  ⟨4629252,4852113⟩,
  ⟨4628957,4851831⟩,
  ⟨4628663,4851548⟩,
  ⟨4628368,4851266⟩,
  ⟨4628074,4850984⟩
]

theorem screenB531900Block01376_01408 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01376 screenB531900Boundary01408 screenB531900Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 1376 screenB531900Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows01408_01440 : List CellEndpoint := [
  ⟨4627780,4850702⟩,
  ⟨4627486,4850421⟩,
  ⟨4627192,4850139⟩,
  ⟨4626898,4849858⟩,
  ⟨4626605,4849577⟩,
  ⟨4626312,4849296⟩,
  ⟨4626019,4849015⟩,
  ⟨4625726,4848735⟩,
  ⟨4625433,4848454⟩,
  ⟨4625141,4848174⟩,
  ⟨4624849,4847894⟩,
  ⟨4624557,4847615⟩,
  ⟨4624265,4847335⟩,
  ⟨4623973,4847056⟩,
  ⟨4623682,4846776⟩,
  ⟨4623390,4846497⟩,
  ⟨4623099,4846218⟩,
  ⟨4622808,4845940⟩,
  ⟨4622517,4845661⟩,
  ⟨4622227,4845383⟩,
  ⟨4621937,4845105⟩,
  ⟨4621646,4844827⟩,
  ⟨4621356,4844549⟩,
  ⟨4621067,4844271⟩,
  ⟨4620777,4843994⟩,
  ⟨4620488,4843717⟩,
  ⟨4620198,4843439⟩,
  ⟨4619909,4843163⟩,
  ⟨4619620,4842886⟩,
  ⟨4619332,4842609⟩,
  ⟨4619043,4842333⟩,
  ⟨4618755,4842057⟩
]

theorem screenB531900Block01408_01440 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01408 screenB531900Boundary01440 screenB531900Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 1408 screenB531900Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows01440_01472 : List CellEndpoint := [
  ⟨4618467,4841781⟩,
  ⟨4618179,4841505⟩,
  ⟨4617891,4841229⟩,
  ⟨4617603,4840954⟩,
  ⟨4617316,4840678⟩,
  ⟨4617029,4840403⟩,
  ⟨4616742,4840128⟩,
  ⟨4616455,4839854⟩,
  ⟨4616168,4839579⟩,
  ⟨4615882,4839305⟩,
  ⟨4615595,4839030⟩,
  ⟨4615309,4838756⟩,
  ⟨4615023,4838482⟩,
  ⟨4614737,4838209⟩,
  ⟨4614452,4837935⟩,
  ⟨4614166,4837662⟩,
  ⟨4613881,4837388⟩,
  ⟨4613596,4837115⟩,
  ⟨4613311,4836843⟩,
  ⟨4613026,4836570⟩,
  ⟨4612742,4836297⟩,
  ⟨4612458,4836025⟩,
  ⟨4612173,4835753⟩,
  ⟨4611889,4835481⟩,
  ⟨4611606,4835209⟩,
  ⟨4611322,4834937⟩,
  ⟨4611039,4834666⟩,
  ⟨4610755,4834395⟩,
  ⟨4610472,4834123⟩,
  ⟨4610189,4833852⟩,
  ⟨4609906,4833582⟩,
  ⟨4609624,4833311⟩
]

theorem screenB531900Block01440_01472 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01440 screenB531900Boundary01472 screenB531900Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 1440 screenB531900Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows01472_01504 : List CellEndpoint := [
  ⟨4609341,4833041⟩,
  ⟨4609059,4832770⟩,
  ⟨4608777,4832500⟩,
  ⟨4608495,4832230⟩,
  ⟨4608214,4831960⟩,
  ⟨4607932,4831691⟩,
  ⟨4607651,4831421⟩,
  ⟨4607370,4831152⟩,
  ⟨4607089,4830883⟩,
  ⟨4606808,4830614⟩,
  ⟨4606527,4830345⟩,
  ⟨4606247,4830077⟩,
  ⟨4605966,4829808⟩,
  ⟨4605686,4829540⟩,
  ⟨4605406,4829272⟩,
  ⟨4605126,4829004⟩,
  ⟨4604847,4828736⟩,
  ⟨4604567,4828468⟩,
  ⟨4604288,4828201⟩,
  ⟨4604009,4827934⟩,
  ⟨4603730,4827667⟩,
  ⟨4603451,4827400⟩,
  ⟨4603173,4827133⟩,
  ⟨4602894,4826866⟩,
  ⟨4602616,4826600⟩,
  ⟨4602338,4826333⟩,
  ⟨4602060,4826067⟩,
  ⟨4601782,4825801⟩,
  ⟨4601505,4825536⟩,
  ⟨4601227,4825270⟩,
  ⟨4600950,4825004⟩,
  ⟨4600673,4824739⟩
]

theorem screenB531900Block01472_01504 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01472 screenB531900Boundary01504 screenB531900Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 1472 screenB531900Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows01504_01536 : List CellEndpoint := [
  ⟨4600396,4824474⟩,
  ⟨4600120,4824209⟩,
  ⟨4599843,4823944⟩,
  ⟨4599567,4823680⟩,
  ⟨4599290,4823415⟩,
  ⟨4599014,4823151⟩,
  ⟨4598738,4822887⟩,
  ⟨4598463,4822623⟩,
  ⟨4598187,4822359⟩,
  ⟨4597912,4822095⟩,
  ⟨4597637,4821832⟩,
  ⟨4597362,4821568⟩,
  ⟨4597087,4821305⟩,
  ⟨4596812,4821042⟩,
  ⟨4596537,4820779⟩,
  ⟨4596263,4820516⟩,
  ⟨4595989,4820254⟩,
  ⟨4595715,4819991⟩,
  ⟨4595441,4819729⟩,
  ⟨4595167,4819467⟩,
  ⟨4594894,4819205⟩,
  ⟨4594620,4818943⟩,
  ⟨4594347,4818682⟩,
  ⟨4594074,4818420⟩,
  ⟨4593801,4818159⟩,
  ⟨4593528,4817898⟩,
  ⟨4593256,4817637⟩,
  ⟨4592983,4817376⟩,
  ⟨4592711,4817115⟩,
  ⟨4592439,4816855⟩,
  ⟨4592167,4816594⟩,
  ⟨4591895,4816334⟩
]

theorem screenB531900Block01504_01536 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01504 screenB531900Boundary01536 screenB531900Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 1504 screenB531900Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows01536_01568 : List CellEndpoint := [
  ⟨4591624,4816074⟩,
  ⟨4591352,4815814⟩,
  ⟨4591081,4815555⟩,
  ⟨4590810,4815295⟩,
  ⟨4590539,4815036⟩,
  ⟨4590268,4814776⟩,
  ⟨4589997,4814517⟩,
  ⟨4589727,4814258⟩,
  ⟨4589457,4814000⟩,
  ⟨4589187,4813741⟩,
  ⟨4588917,4813482⟩,
  ⟨4588647,4813224⟩,
  ⟨4588377,4812966⟩,
  ⟨4588108,4812708⟩,
  ⟨4587838,4812450⟩,
  ⟨4587569,4812192⟩,
  ⟨4587300,4811935⟩,
  ⟨4587031,4811677⟩,
  ⟨4586762,4811420⟩,
  ⟨4586494,4811163⟩,
  ⟨4586225,4810906⟩,
  ⟨4585957,4810649⟩,
  ⟨4585689,4810393⟩,
  ⟨4585421,4810136⟩,
  ⟨4585153,4809880⟩,
  ⟨4584886,4809624⟩,
  ⟨4584618,4809368⟩,
  ⟨4584351,4809112⟩,
  ⟨4584084,4808856⟩,
  ⟨4583817,4808600⟩,
  ⟨4583550,4808345⟩,
  ⟨4583283,4808090⟩
]

theorem screenB531900Block01536_01568 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01536 screenB531900Boundary01568 screenB531900Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 1536 screenB531900Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows01568_01600 : List CellEndpoint := [
  ⟨4583017,4807834⟩,
  ⟨4582751,4807579⟩,
  ⟨4582484,4807325⟩,
  ⟨4582218,4807070⟩,
  ⟨4581952,4806815⟩,
  ⟨4581687,4806561⟩,
  ⟨4581421,4806307⟩,
  ⟨4581156,4806053⟩,
  ⟨4580890,4805799⟩,
  ⟨4580625,4805545⟩,
  ⟨4580360,4805291⟩,
  ⟨4580095,4805038⟩,
  ⟨4579831,4804784⟩,
  ⟨4579566,4804531⟩,
  ⟨4579302,4804278⟩,
  ⟨4579038,4804025⟩,
  ⟨4578774,4803773⟩,
  ⟨4578510,4803520⟩,
  ⟨4578246,4803268⟩,
  ⟨4577982,4803015⟩,
  ⟨4577719,4802763⟩,
  ⟨4577456,4802511⟩,
  ⟨4577192,4802259⟩,
  ⟨4576929,4802007⟩,
  ⟨4576667,4801756⟩,
  ⟨4576404,4801504⟩,
  ⟨4576141,4801253⟩,
  ⟨4575879,4801002⟩,
  ⟨4575617,4800751⟩,
  ⟨4575355,4800500⟩,
  ⟨4575093,4800249⟩,
  ⟨4574831,4799999⟩
]

theorem screenB531900Block01568_01600 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01568 screenB531900Boundary01600 screenB531900Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 1568 screenB531900Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows01600_01632 : List CellEndpoint := [
  ⟨4574569,4799748⟩,
  ⟨4574308,4799498⟩,
  ⟨4574047,4799248⟩,
  ⟨4573785,4798998⟩,
  ⟨4573524,4798748⟩,
  ⟨4573263,4798498⟩,
  ⟨4573003,4798249⟩,
  ⟨4572742,4797999⟩,
  ⟨4572482,4797750⟩,
  ⟨4572221,4797501⟩,
  ⟨4571961,4797252⟩,
  ⟨4571701,4797003⟩,
  ⟨4571441,4796755⟩,
  ⟨4571182,4796506⟩,
  ⟨4570922,4796258⟩,
  ⟨4570663,4796009⟩,
  ⟨4570403,4795761⟩,
  ⟨4570144,4795513⟩,
  ⟨4569885,4795265⟩,
  ⟨4569627,4795018⟩,
  ⟨4569368,4794770⟩,
  ⟨4569109,4794523⟩,
  ⟨4568851,4794275⟩,
  ⟨4568593,4794028⟩,
  ⟨4568335,4793781⟩,
  ⟨4568077,4793534⟩,
  ⟨4567819,4793288⟩,
  ⟨4567561,4793041⟩,
  ⟨4567304,4792795⟩,
  ⟨4567046,4792548⟩,
  ⟨4566789,4792302⟩,
  ⟨4566532,4792056⟩
]

theorem screenB531900Block01600_01632 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01600 screenB531900Boundary01632 screenB531900Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 1600 screenB531900Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows01632_01664 : List CellEndpoint := [
  ⟨4566275,4791810⟩,
  ⟨4566018,4791564⟩,
  ⟨4565762,4791319⟩,
  ⟨4565505,4791073⟩,
  ⟨4565249,4790828⟩,
  ⟨4564993,4790583⟩,
  ⟨4564736,4790338⟩,
  ⟨4564481,4790093⟩,
  ⟨4564225,4789848⟩,
  ⟨4563969,4789603⟩,
  ⟨4563714,4789359⟩,
  ⟨4563458,4789115⟩,
  ⟨4563203,4788870⟩,
  ⟨4562948,4788626⟩,
  ⟨4562693,4788382⟩,
  ⟨4562438,4788138⟩,
  ⟨4562184,4787895⟩,
  ⟨4561929,4787651⟩,
  ⟨4561675,4787408⟩,
  ⟨4561420,4787165⟩,
  ⟨4561166,4786921⟩,
  ⟨4560912,4786678⟩,
  ⟨4560659,4786436⟩,
  ⟨4560405,4786193⟩,
  ⟨4560151,4785950⟩,
  ⟨4559898,4785708⟩,
  ⟨4559645,4785465⟩,
  ⟨4559392,4785223⟩,
  ⟨4559139,4784981⟩,
  ⟨4558886,4784739⟩,
  ⟨4558633,4784497⟩,
  ⟨4558381,4784256⟩
]

theorem screenB531900Block01632_01664 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01632 screenB531900Boundary01664 screenB531900Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 1632 screenB531900Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows01664_01696 : List CellEndpoint := [
  ⟨4558128,4784014⟩,
  ⟨4557876,4783773⟩,
  ⟨4557624,4783532⟩,
  ⟨4557372,4783290⟩,
  ⟨4557120,4783050⟩,
  ⟨4556868,4782809⟩,
  ⟨4556617,4782568⟩,
  ⟨4556365,4782327⟩,
  ⟨4556114,4782087⟩,
  ⟨4555863,4781847⟩,
  ⟨4555612,4781606⟩,
  ⟨4555361,4781366⟩,
  ⟨4555110,4781126⟩,
  ⟨4554859,4780887⟩,
  ⟨4554609,4780647⟩,
  ⟨4554359,4780407⟩,
  ⟨4554108,4780168⟩,
  ⟨4553858,4779929⟩,
  ⟨4553608,4779690⟩,
  ⟨4553359,4779451⟩,
  ⟨4553109,4779212⟩,
  ⟨4552859,4778973⟩,
  ⟨4552610,4778734⟩,
  ⟨4552361,4778496⟩,
  ⟨4552112,4778258⟩,
  ⟨4551863,4778019⟩,
  ⟨4551614,4777781⟩,
  ⟨4551365,4777543⟩,
  ⟨4551116,4777305⟩,
  ⟨4550868,4777068⟩,
  ⟨4550620,4776830⟩,
  ⟨4550371,4776593⟩
]

theorem screenB531900Block01664_01696 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01664 screenB531900Boundary01696 screenB531900Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 1664 screenB531900Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows01696_01728 : List CellEndpoint := [
  ⟨4550123,4776355⟩,
  ⟨4549876,4776118⟩,
  ⟨4549628,4775881⟩,
  ⟨4549380,4775644⟩,
  ⟨4549133,4775407⟩,
  ⟨4548885,4775171⟩,
  ⟨4548638,4774934⟩,
  ⟨4548391,4774698⟩,
  ⟨4548144,4774461⟩,
  ⟨4547897,4774225⟩,
  ⟨4547650,4773989⟩,
  ⟨4547404,4773753⟩,
  ⟨4547157,4773518⟩,
  ⟨4546911,4773282⟩,
  ⟨4546665,4773046⟩,
  ⟨4546419,4772811⟩,
  ⟨4546173,4772576⟩,
  ⟨4545927,4772341⟩,
  ⟨4545681,4772106⟩,
  ⟨4545436,4771871⟩,
  ⟨4545190,4771636⟩,
  ⟨4544945,4771401⟩,
  ⟨4544700,4771167⟩,
  ⟨4544455,4770932⟩,
  ⟨4544210,4770698⟩,
  ⟨4543965,4770464⟩,
  ⟨4543721,4770230⟩,
  ⟨4543476,4769996⟩,
  ⟨4543232,4769762⟩,
  ⟨4542987,4769529⟩,
  ⟨4542743,4769295⟩,
  ⟨4542499,4769062⟩
]

theorem screenB531900Block01696_01728 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01696 screenB531900Boundary01728 screenB531900Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 1696 screenB531900Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows01728_01760 : List CellEndpoint := [
  ⟨4542256,4768829⟩,
  ⟨4542012,4768595⟩,
  ⟨4541768,4768362⟩,
  ⟨4541525,4768130⟩,
  ⟨4541281,4767897⟩,
  ⟨4541038,4767664⟩,
  ⟨4540795,4767432⟩,
  ⟨4540552,4767199⟩,
  ⟨4540309,4766967⟩,
  ⟨4540067,4766735⟩,
  ⟨4539824,4766503⟩,
  ⟨4539582,4766271⟩,
  ⟨4539339,4766039⟩,
  ⟨4539097,4765807⟩,
  ⟨4538855,4765576⟩,
  ⟨4538613,4765345⟩,
  ⟨4538371,4765113⟩,
  ⟨4538130,4764882⟩,
  ⟨4537888,4764651⟩,
  ⟨4537647,4764420⟩,
  ⟨4537406,4764189⟩,
  ⟨4537164,4763959⟩,
  ⟨4536923,4763728⟩,
  ⟨4536682,4763498⟩,
  ⟨4536442,4763267⟩,
  ⟨4536201,4763037⟩,
  ⟨4535960,4762807⟩,
  ⟨4535720,4762577⟩,
  ⟨4535480,4762347⟩,
  ⟨4535240,4762118⟩,
  ⟨4534999,4761888⟩,
  ⟨4534760,4761659⟩
]

theorem screenB531900Block01728_01760 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01728 screenB531900Boundary01760 screenB531900Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 1728 screenB531900Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows01760_01792 : List CellEndpoint := [
  ⟨4534520,4761429⟩,
  ⟨4534280,4761200⟩,
  ⟨4534041,4760971⟩,
  ⟨4533801,4760742⟩,
  ⟨4533562,4760513⟩,
  ⟨4533323,4760284⟩,
  ⟨4533084,4760056⟩,
  ⟨4532845,4759827⟩,
  ⟨4532606,4759599⟩,
  ⟨4532367,4759370⟩,
  ⟨4532129,4759142⟩,
  ⟨4531890,4758914⟩,
  ⟨4531652,4758686⟩,
  ⟨4531414,4758459⟩,
  ⟨4531176,4758231⟩,
  ⟨4530938,4758003⟩,
  ⟨4530700,4757776⟩,
  ⟨4530462,4757549⟩,
  ⟨4530225,4757321⟩,
  ⟨4529987,4757094⟩,
  ⟨4529750,4756867⟩,
  ⟨4529513,4756640⟩,
  ⟨4529276,4756414⟩,
  ⟨4529039,4756187⟩,
  ⟨4528802,4755961⟩,
  ⟨4528565,4755734⟩,
  ⟨4528328,4755508⟩,
  ⟨4528092,4755282⟩,
  ⟨4527856,4755056⟩,
  ⟨4527619,4754830⟩,
  ⟨4527383,4754604⟩,
  ⟨4527147,4754378⟩
]

theorem screenB531900Block01760_01792 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01760 screenB531900Boundary01792 screenB531900Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 1760 screenB531900Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows01792_01824 : List CellEndpoint := [
  ⟨4526911,4754153⟩,
  ⟨4526676,4753927⟩,
  ⟨4526440,4753702⟩,
  ⟨4526205,4753477⟩,
  ⟨4525969,4753252⟩,
  ⟨4525734,4753027⟩,
  ⟨4525499,4752802⟩,
  ⟨4525264,4752577⟩,
  ⟨4525029,4752352⟩,
  ⟨4524794,4752128⟩,
  ⟨4524559,4751903⟩,
  ⟨4524325,4751679⟩,
  ⟨4524090,4751455⟩,
  ⟨4523856,4751231⟩,
  ⟨4523622,4751007⟩,
  ⟨4523388,4750783⟩,
  ⟨4523154,4750559⟩,
  ⟨4522920,4750336⟩,
  ⟨4522686,4750112⟩,
  ⟨4522453,4749889⟩,
  ⟨4522219,4749665⟩,
  ⟨4521986,4749442⟩,
  ⟨4521752,4749219⟩,
  ⟨4521519,4748996⟩,
  ⟨4521286,4748773⟩,
  ⟨4521053,4748551⟩,
  ⟨4520821,4748328⟩,
  ⟨4520588,4748106⟩,
  ⟨4520355,4747883⟩,
  ⟨4520123,4747661⟩,
  ⟨4519891,4747439⟩,
  ⟨4519658,4747217⟩
]

theorem screenB531900Block01792_01824 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01792 screenB531900Boundary01824 screenB531900Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 1792 screenB531900Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows01824_01856 : List CellEndpoint := [
  ⟨4519426,4746995⟩,
  ⟨4519194,4746773⟩,
  ⟨4518962,4746551⟩,
  ⟨4518731,4746330⟩,
  ⟨4518499,4746108⟩,
  ⟨4518267,4745887⟩,
  ⟨4518036,4745666⟩,
  ⟨4517805,4745445⟩,
  ⟨4517574,4745224⟩,
  ⟨4517343,4745003⟩,
  ⟨4517112,4744782⟩,
  ⟨4516881,4744561⟩,
  ⟨4516650,4744341⟩,
  ⟨4516420,4744120⟩,
  ⟨4516189,4743900⟩,
  ⟨4515959,4743680⟩,
  ⟨4515728,4743459⟩,
  ⟨4515498,4743239⟩,
  ⟨4515268,4743019⟩,
  ⟨4515038,4742800⟩,
  ⟨4514809,4742580⟩,
  ⟨4514579,4742360⟩,
  ⟨4514349,4742141⟩,
  ⟨4514120,4741921⟩,
  ⟨4513891,4741702⟩,
  ⟨4513661,4741483⟩,
  ⟨4513432,4741264⟩,
  ⟨4513203,4741045⟩,
  ⟨4512974,4740826⟩,
  ⟨4512746,4740607⟩,
  ⟨4512517,4740389⟩,
  ⟨4512288,4740170⟩
]

theorem screenB531900Block01824_01856 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01824 screenB531900Boundary01856 screenB531900Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 1824 screenB531900Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows01856_01888 : List CellEndpoint := [
  ⟨4512060,4739952⟩,
  ⟨4511832,4739734⟩,
  ⟨4511603,4739515⟩,
  ⟨4511375,4739297⟩,
  ⟨4511147,4739079⟩,
  ⟨4510920,4738862⟩,
  ⟨4510692,4738644⟩,
  ⟨4510464,4738426⟩,
  ⟨4510237,4738209⟩,
  ⟨4510009,4737991⟩,
  ⟨4509782,4737774⟩,
  ⟨4509555,4737557⟩,
  ⟨4509328,4737340⟩,
  ⟨4509101,4737123⟩,
  ⟨4508874,4736906⟩,
  ⟨4508647,4736689⟩,
  ⟨4508420,4736472⟩,
  ⟨4508194,4736256⟩,
  ⟨4507967,4736039⟩,
  ⟨4507741,4735823⟩,
  ⟨4507515,4735607⟩,
  ⟨4507289,4735391⟩,
  ⟨4507063,4735174⟩,
  ⟨4506837,4734959⟩,
  ⟨4506611,4734743⟩,
  ⟨4506385,4734527⟩,
  ⟨4506160,4734311⟩,
  ⟨4505934,4734096⟩,
  ⟨4505709,4733880⟩,
  ⟨4505484,4733665⟩,
  ⟨4505259,4733450⟩,
  ⟨4505034,4733235⟩
]

theorem screenB531900Block01856_01888 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01856 screenB531900Boundary01888 screenB531900Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 1856 screenB531900Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows01888_01920 : List CellEndpoint := [
  ⟨4504809,4733020⟩,
  ⟨4504584,4732805⟩,
  ⟨4504359,4732590⟩,
  ⟨4504135,4732376⟩,
  ⟨4503910,4732161⟩,
  ⟨4503686,4731947⟩,
  ⟨4503462,4731732⟩,
  ⟨4503238,4731518⟩,
  ⟨4503014,4731304⟩,
  ⟨4502790,4731090⟩,
  ⟨4502566,4730876⟩,
  ⟨4502342,4730662⟩,
  ⟨4502119,4730448⟩,
  ⟨4501895,4730235⟩,
  ⟨4501672,4730021⟩,
  ⟨4501448,4729808⟩,
  ⟨4501225,4729594⟩,
  ⟨4501002,4729381⟩,
  ⟨4500779,4729168⟩,
  ⟨4500556,4728955⟩,
  ⟨4500334,4728742⟩,
  ⟨4500111,4728529⟩,
  ⟨4499888,4728317⟩,
  ⟨4499666,4728104⟩,
  ⟨4499444,4727891⟩,
  ⟨4499221,4727679⟩,
  ⟨4498999,4727467⟩,
  ⟨4498777,4727255⟩,
  ⟨4498555,4727043⟩,
  ⟨4498334,4726831⟩,
  ⟨4498112,4726619⟩,
  ⟨4497890,4726407⟩
]

theorem screenB531900Block01888_01920 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01888 screenB531900Boundary01920 screenB531900Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 1888 screenB531900Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows01920_01952 : List CellEndpoint := [
  ⟨4497669,4726195⟩,
  ⟨4497448,4725984⟩,
  ⟨4497226,4725772⟩,
  ⟨4497005,4725561⟩,
  ⟨4496784,4725349⟩,
  ⟨4496563,4725138⟩,
  ⟨4496342,4724927⟩,
  ⟨4496122,4724716⟩,
  ⟨4495901,4724505⟩,
  ⟨4495680,4724295⟩,
  ⟨4495460,4724084⟩,
  ⟨4495240,4723873⟩,
  ⟨4495020,4723663⟩,
  ⟨4494799,4723453⟩,
  ⟨4494579,4723242⟩,
  ⟨4494359,4723032⟩,
  ⟨4494140,4722822⟩,
  ⟨4493920,4722612⟩,
  ⟨4493700,4722402⟩,
  ⟨4493481,4722192⟩,
  ⟨4493262,4721983⟩,
  ⟨4493042,4721773⟩,
  ⟨4492823,4721564⟩,
  ⟨4492604,4721354⟩,
  ⟨4492385,4721145⟩,
  ⟨4492166,4720936⟩,
  ⟨4491947,4720727⟩,
  ⟨4491729,4720518⟩,
  ⟨4491510,4720309⟩,
  ⟨4491292,4720100⟩,
  ⟨4491073,4719891⟩,
  ⟨4490855,4719683⟩
]

theorem screenB531900Block01920_01952 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01920 screenB531900Boundary01952 screenB531900Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 1920 screenB531900Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows01952_01984 : List CellEndpoint := [
  ⟨4490637,4719474⟩,
  ⟨4490419,4719266⟩,
  ⟨4490201,4719058⟩,
  ⟨4489983,4718849⟩,
  ⟨4489765,4718641⟩,
  ⟨4489548,4718433⟩,
  ⟨4489330,4718226⟩,
  ⟨4489113,4718018⟩,
  ⟨4488895,4717810⟩,
  ⟨4488678,4717602⟩,
  ⟨4488461,4717395⟩,
  ⟨4488244,4717187⟩,
  ⟨4488027,4716980⟩,
  ⟨4487810,4716773⟩,
  ⟨4487593,4716566⟩,
  ⟨4487377,4716359⟩,
  ⟨4487160,4716152⟩,
  ⟨4486944,4715945⟩,
  ⟨4486727,4715738⟩,
  ⟨4486511,4715532⟩,
  ⟨4486295,4715325⟩,
  ⟨4486079,4715119⟩,
  ⟨4485863,4714912⟩,
  ⟨4485647,4714706⟩,
  ⟨4485432,4714500⟩,
  ⟨4485216,4714294⟩,
  ⟨4485000,4714088⟩,
  ⟨4484785,4713882⟩,
  ⟨4484570,4713676⟩,
  ⟨4484354,4713471⟩,
  ⟨4484139,4713265⟩,
  ⟨4483924,4713060⟩
]

theorem screenB531900Block01952_01984 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01952 screenB531900Boundary01984 screenB531900Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 1952 screenB531900Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows01984_02016 : List CellEndpoint := [
  ⟨4483709,4712854⟩,
  ⟨4483494,4712649⟩,
  ⟨4483280,4712444⟩,
  ⟨4483065,4712239⟩,
  ⟨4482850,4712034⟩,
  ⟨4482636,4711829⟩,
  ⟨4482422,4711624⟩,
  ⟨4482207,4711419⟩,
  ⟨4481993,4711214⟩,
  ⟨4481779,4711010⟩,
  ⟨4481565,4710806⟩,
  ⟨4481351,4710601⟩,
  ⟨4481138,4710397⟩,
  ⟨4480924,4710193⟩,
  ⟨4480710,4709989⟩,
  ⟨4480497,4709785⟩,
  ⟨4480284,4709581⟩,
  ⟨4480070,4709377⟩,
  ⟨4479857,4709173⟩,
  ⟨4479644,4708970⟩,
  ⟨4479431,4708766⟩,
  ⟨4479218,4708563⟩,
  ⟨4479005,4708360⟩,
  ⟨4478793,4708156⟩,
  ⟨4478580,4707953⟩,
  ⟨4478368,4707750⟩,
  ⟨4478155,4707547⟩,
  ⟨4477943,4707344⟩,
  ⟨4477731,4707142⟩,
  ⟨4477519,4706939⟩,
  ⟨4477307,4706736⟩,
  ⟨4477095,4706534⟩
]

theorem screenB531900Block01984_02016 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01984 screenB531900Boundary02016 screenB531900Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 1984 screenB531900Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows02016_02048 : List CellEndpoint := [
  ⟨4476883,4706332⟩,
  ⟨4476671,4706129⟩,
  ⟨4476459,4705927⟩,
  ⟨4476248,4705725⟩,
  ⟨4476036,4705523⟩,
  ⟨4475825,4705321⟩,
  ⟨4475614,4705119⟩,
  ⟨4475403,4704917⟩,
  ⟨4475192,4704716⟩,
  ⟨4474981,4704514⟩,
  ⟨4474770,4704313⟩,
  ⟨4474559,4704111⟩,
  ⟨4474348,4703910⟩,
  ⟨4474138,4703709⟩,
  ⟨4473927,4703508⟩,
  ⟨4473717,4703307⟩,
  ⟨4473507,4703106⟩,
  ⟨4473296,4702905⟩,
  ⟨4473086,4702704⟩,
  ⟨4472876,4702504⟩,
  ⟨4472666,4702303⟩,
  ⟨4472456,4702103⟩,
  ⟨4472247,4701902⟩,
  ⟨4472037,4701702⟩,
  ⟨4471827,4701502⟩,
  ⟨4471618,4701302⟩,
  ⟨4471409,4701102⟩,
  ⟨4471199,4700902⟩,
  ⟨4470990,4700702⟩,
  ⟨4470781,4700502⟩,
  ⟨4470572,4700302⟩,
  ⟨4470363,4700103⟩
]

theorem screenB531900Block02016_02048 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02016 screenB531900Boundary02048 screenB531900Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 2016 screenB531900Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows01024_01088 : List CellEndpoint := screenB531900Rows01024_01056++screenB531900Rows01056_01088
theorem screenB531900Block01024_01088 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01024 screenB531900Boundary01088 screenB531900Rows01024_01088 :=
  screenB531900Block01024_01056.append screenB531900Block01056_01088

def screenB531900Rows01088_01152 : List CellEndpoint := screenB531900Rows01088_01120++screenB531900Rows01120_01152
theorem screenB531900Block01088_01152 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01088 screenB531900Boundary01152 screenB531900Rows01088_01152 :=
  screenB531900Block01088_01120.append screenB531900Block01120_01152

def screenB531900Rows01024_01152 : List CellEndpoint := screenB531900Rows01024_01088++screenB531900Rows01088_01152
theorem screenB531900Block01024_01152 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01024 screenB531900Boundary01152 screenB531900Rows01024_01152 :=
  screenB531900Block01024_01088.append screenB531900Block01088_01152

def screenB531900Rows01152_01216 : List CellEndpoint := screenB531900Rows01152_01184++screenB531900Rows01184_01216
theorem screenB531900Block01152_01216 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01152 screenB531900Boundary01216 screenB531900Rows01152_01216 :=
  screenB531900Block01152_01184.append screenB531900Block01184_01216

def screenB531900Rows01216_01280 : List CellEndpoint := screenB531900Rows01216_01248++screenB531900Rows01248_01280
theorem screenB531900Block01216_01280 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01216 screenB531900Boundary01280 screenB531900Rows01216_01280 :=
  screenB531900Block01216_01248.append screenB531900Block01248_01280

def screenB531900Rows01152_01280 : List CellEndpoint := screenB531900Rows01152_01216++screenB531900Rows01216_01280
theorem screenB531900Block01152_01280 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01152 screenB531900Boundary01280 screenB531900Rows01152_01280 :=
  screenB531900Block01152_01216.append screenB531900Block01216_01280

def screenB531900Rows01024_01280 : List CellEndpoint := screenB531900Rows01024_01152++screenB531900Rows01152_01280
theorem screenB531900Block01024_01280 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01024 screenB531900Boundary01280 screenB531900Rows01024_01280 :=
  screenB531900Block01024_01152.append screenB531900Block01152_01280

def screenB531900Rows01280_01344 : List CellEndpoint := screenB531900Rows01280_01312++screenB531900Rows01312_01344
theorem screenB531900Block01280_01344 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01280 screenB531900Boundary01344 screenB531900Rows01280_01344 :=
  screenB531900Block01280_01312.append screenB531900Block01312_01344

def screenB531900Rows01344_01408 : List CellEndpoint := screenB531900Rows01344_01376++screenB531900Rows01376_01408
theorem screenB531900Block01344_01408 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01344 screenB531900Boundary01408 screenB531900Rows01344_01408 :=
  screenB531900Block01344_01376.append screenB531900Block01376_01408

def screenB531900Rows01280_01408 : List CellEndpoint := screenB531900Rows01280_01344++screenB531900Rows01344_01408
theorem screenB531900Block01280_01408 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01280 screenB531900Boundary01408 screenB531900Rows01280_01408 :=
  screenB531900Block01280_01344.append screenB531900Block01344_01408

def screenB531900Rows01408_01472 : List CellEndpoint := screenB531900Rows01408_01440++screenB531900Rows01440_01472
theorem screenB531900Block01408_01472 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01408 screenB531900Boundary01472 screenB531900Rows01408_01472 :=
  screenB531900Block01408_01440.append screenB531900Block01440_01472

def screenB531900Rows01472_01536 : List CellEndpoint := screenB531900Rows01472_01504++screenB531900Rows01504_01536
theorem screenB531900Block01472_01536 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01472 screenB531900Boundary01536 screenB531900Rows01472_01536 :=
  screenB531900Block01472_01504.append screenB531900Block01504_01536

def screenB531900Rows01408_01536 : List CellEndpoint := screenB531900Rows01408_01472++screenB531900Rows01472_01536
theorem screenB531900Block01408_01536 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01408 screenB531900Boundary01536 screenB531900Rows01408_01536 :=
  screenB531900Block01408_01472.append screenB531900Block01472_01536

def screenB531900Rows01280_01536 : List CellEndpoint := screenB531900Rows01280_01408++screenB531900Rows01408_01536
theorem screenB531900Block01280_01536 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01280 screenB531900Boundary01536 screenB531900Rows01280_01536 :=
  screenB531900Block01280_01408.append screenB531900Block01408_01536

def screenB531900Rows01024_01536 : List CellEndpoint := screenB531900Rows01024_01280++screenB531900Rows01280_01536
theorem screenB531900Block01024_01536 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01024 screenB531900Boundary01536 screenB531900Rows01024_01536 :=
  screenB531900Block01024_01280.append screenB531900Block01280_01536

def screenB531900Rows01536_01600 : List CellEndpoint := screenB531900Rows01536_01568++screenB531900Rows01568_01600
theorem screenB531900Block01536_01600 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01536 screenB531900Boundary01600 screenB531900Rows01536_01600 :=
  screenB531900Block01536_01568.append screenB531900Block01568_01600

def screenB531900Rows01600_01664 : List CellEndpoint := screenB531900Rows01600_01632++screenB531900Rows01632_01664
theorem screenB531900Block01600_01664 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01600 screenB531900Boundary01664 screenB531900Rows01600_01664 :=
  screenB531900Block01600_01632.append screenB531900Block01632_01664

def screenB531900Rows01536_01664 : List CellEndpoint := screenB531900Rows01536_01600++screenB531900Rows01600_01664
theorem screenB531900Block01536_01664 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01536 screenB531900Boundary01664 screenB531900Rows01536_01664 :=
  screenB531900Block01536_01600.append screenB531900Block01600_01664

def screenB531900Rows01664_01728 : List CellEndpoint := screenB531900Rows01664_01696++screenB531900Rows01696_01728
theorem screenB531900Block01664_01728 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01664 screenB531900Boundary01728 screenB531900Rows01664_01728 :=
  screenB531900Block01664_01696.append screenB531900Block01696_01728

def screenB531900Rows01728_01792 : List CellEndpoint := screenB531900Rows01728_01760++screenB531900Rows01760_01792
theorem screenB531900Block01728_01792 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01728 screenB531900Boundary01792 screenB531900Rows01728_01792 :=
  screenB531900Block01728_01760.append screenB531900Block01760_01792

def screenB531900Rows01664_01792 : List CellEndpoint := screenB531900Rows01664_01728++screenB531900Rows01728_01792
theorem screenB531900Block01664_01792 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01664 screenB531900Boundary01792 screenB531900Rows01664_01792 :=
  screenB531900Block01664_01728.append screenB531900Block01728_01792

def screenB531900Rows01536_01792 : List CellEndpoint := screenB531900Rows01536_01664++screenB531900Rows01664_01792
theorem screenB531900Block01536_01792 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01536 screenB531900Boundary01792 screenB531900Rows01536_01792 :=
  screenB531900Block01536_01664.append screenB531900Block01664_01792

def screenB531900Rows01792_01856 : List CellEndpoint := screenB531900Rows01792_01824++screenB531900Rows01824_01856
theorem screenB531900Block01792_01856 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01792 screenB531900Boundary01856 screenB531900Rows01792_01856 :=
  screenB531900Block01792_01824.append screenB531900Block01824_01856

def screenB531900Rows01856_01920 : List CellEndpoint := screenB531900Rows01856_01888++screenB531900Rows01888_01920
theorem screenB531900Block01856_01920 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01856 screenB531900Boundary01920 screenB531900Rows01856_01920 :=
  screenB531900Block01856_01888.append screenB531900Block01888_01920

def screenB531900Rows01792_01920 : List CellEndpoint := screenB531900Rows01792_01856++screenB531900Rows01856_01920
theorem screenB531900Block01792_01920 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01792 screenB531900Boundary01920 screenB531900Rows01792_01920 :=
  screenB531900Block01792_01856.append screenB531900Block01856_01920

def screenB531900Rows01920_01984 : List CellEndpoint := screenB531900Rows01920_01952++screenB531900Rows01952_01984
theorem screenB531900Block01920_01984 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01920 screenB531900Boundary01984 screenB531900Rows01920_01984 :=
  screenB531900Block01920_01952.append screenB531900Block01952_01984

def screenB531900Rows01984_02048 : List CellEndpoint := screenB531900Rows01984_02016++screenB531900Rows02016_02048
theorem screenB531900Block01984_02048 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01984 screenB531900Boundary02048 screenB531900Rows01984_02048 :=
  screenB531900Block01984_02016.append screenB531900Block02016_02048

def screenB531900Rows01920_02048 : List CellEndpoint := screenB531900Rows01920_01984++screenB531900Rows01984_02048
theorem screenB531900Block01920_02048 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01920 screenB531900Boundary02048 screenB531900Rows01920_02048 :=
  screenB531900Block01920_01984.append screenB531900Block01984_02048

def screenB531900Rows01792_02048 : List CellEndpoint := screenB531900Rows01792_01920++screenB531900Rows01920_02048
theorem screenB531900Block01792_02048 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01792 screenB531900Boundary02048 screenB531900Rows01792_02048 :=
  screenB531900Block01792_01920.append screenB531900Block01920_02048

def screenB531900Rows01536_02048 : List CellEndpoint := screenB531900Rows01536_01792++screenB531900Rows01792_02048
theorem screenB531900Block01536_02048 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01536 screenB531900Boundary02048 screenB531900Rows01536_02048 :=
  screenB531900Block01536_01792.append screenB531900Block01792_02048

def screenB531900Rows01024_02048 : List CellEndpoint := screenB531900Rows01024_01536++screenB531900Rows01536_02048
theorem screenB531900Block01024_02048 : GridCertificateBlock screenB531900Parameters screenB531900Boundary01024 screenB531900Boundary02048 screenB531900Rows01024_02048 :=
  screenB531900Block01024_01536.append screenB531900Block01536_02048

end V8.RealModel.ScreenGrid
