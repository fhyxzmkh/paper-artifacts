import V8Math.ScreenA387000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA387000Rows01024_01056 : List CellEndpoint := [
  ⟨4689055,4909499⟩,
  ⟨4688656,4909116⟩,
  ⟨4688257,4908733⟩,
  ⟨4687859,4908351⟩,
  ⟨4687461,4907969⟩,
  ⟨4687063,4907588⟩,
  ⟨4686666,4907207⟩,
  ⟨4686269,4906826⟩,
  ⟨4685872,4906445⟩,
  ⟨4685476,4906065⟩,
  ⟨4685080,4905686⟩,
  ⟨4684684,4905306⟩,
  ⟨4684289,4904927⟩,
  ⟨4683894,4904548⟩,
  ⟨4683500,4904170⟩,
  ⟨4683105,4903792⟩,
  ⟨4682711,4903414⟩,
  ⟨4682318,4903037⟩,
  ⟨4681925,4902659⟩,
  ⟨4681532,4902283⟩,
  ⟨4681140,4901906⟩,
  ⟨4680747,4901530⟩,
  ⟨4680356,4901154⟩,
  ⟨4679964,4900779⟩,
  ⟨4679573,4900404⟩,
  ⟨4679182,4900029⟩,
  ⟨4678792,4899655⟩,
  ⟨4678402,4899281⟩,
  ⟨4678012,4898907⟩,
  ⟨4677623,4898534⟩,
  ⟨4677234,4898160⟩,
  ⟨4676845,4897788⟩
]

theorem screenA387000Block01024_01056 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01024 screenA387000Boundary01056 screenA387000Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 1024 screenA387000Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows01056_01088 : List CellEndpoint := [
  ⟨4676457,4897415⟩,
  ⟨4676069,4897043⟩,
  ⟨4675681,4896671⟩,
  ⟨4675294,4896300⟩,
  ⟨4674907,4895929⟩,
  ⟨4674520,4895558⟩,
  ⟨4674133,4895187⟩,
  ⟨4673747,4894817⟩,
  ⟨4673362,4894447⟩,
  ⟨4672976,4894078⟩,
  ⟨4672591,4893709⟩,
  ⟨4672207,4893340⟩,
  ⟨4671822,4892971⟩,
  ⟨4671438,4892603⟩,
  ⟨4671055,4892235⟩,
  ⟨4670671,4891867⟩,
  ⟨4670288,4891500⟩,
  ⟨4669905,4891133⟩,
  ⟨4669523,4890766⟩,
  ⟨4669141,4890400⟩,
  ⟨4668759,4890034⟩,
  ⟨4668378,4889668⟩,
  ⟨4667997,4889303⟩,
  ⟨4667616,4888938⟩,
  ⟨4667236,4888573⟩,
  ⟨4666855,4888208⟩,
  ⟨4666476,4887844⟩,
  ⟨4666096,4887480⟩,
  ⟨4665717,4887117⟩,
  ⟨4665338,4886754⟩,
  ⟨4664960,4886391⟩,
  ⟨4664582,4886028⟩
]

theorem screenA387000Block01056_01088 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01056 screenA387000Boundary01088 screenA387000Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 1056 screenA387000Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows01088_01120 : List CellEndpoint := [
  ⟨4664204,4885666⟩,
  ⟨4663826,4885304⟩,
  ⟨4663449,4884942⟩,
  ⟨4663072,4884581⟩,
  ⟨4662695,4884220⟩,
  ⟨4662319,4883859⟩,
  ⟨4661943,4883499⟩,
  ⟨4661567,4883138⟩,
  ⟨4661192,4882779⟩,
  ⟨4660817,4882419⟩,
  ⟨4660442,4882060⟩,
  ⟨4660068,4881701⟩,
  ⟨4659694,4881342⟩,
  ⟨4659320,4880984⟩,
  ⟨4658947,4880626⟩,
  ⟨4658574,4880268⟩,
  ⟨4658201,4879911⟩,
  ⟨4657828,4879554⟩,
  ⟨4657456,4879197⟩,
  ⟨4657084,4878840⟩,
  ⟨4656712,4878484⟩,
  ⟨4656341,4878128⟩,
  ⟨4655970,4877772⟩,
  ⟨4655599,4877417⟩,
  ⟨4655229,4877062⟩,
  ⟨4654859,4876707⟩,
  ⟨4654489,4876353⟩,
  ⟨4654120,4875998⟩,
  ⟨4653751,4875645⟩,
  ⟨4653382,4875291⟩,
  ⟨4653013,4874938⟩,
  ⟨4652645,4874585⟩
]

theorem screenA387000Block01088_01120 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01088 screenA387000Boundary01120 screenA387000Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 1088 screenA387000Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows01120_01152 : List CellEndpoint := [
  ⟨4652277,4874232⟩,
  ⟨4651909,4873880⟩,
  ⟨4651542,4873527⟩,
  ⟨4651175,4873176⟩,
  ⟨4650808,4872824⟩,
  ⟨4650442,4872473⟩,
  ⟨4650076,4872122⟩,
  ⟨4649710,4871771⟩,
  ⟨4649344,4871421⟩,
  ⟨4648979,4871071⟩,
  ⟨4648614,4870721⟩,
  ⟨4648249,4870371⟩,
  ⟨4647885,4870022⟩,
  ⟨4647521,4869673⟩,
  ⟨4647157,4869324⟩,
  ⟨4646794,4868976⟩,
  ⟨4646431,4868628⟩,
  ⟨4646068,4868280⟩,
  ⟨4645705,4867933⟩,
  ⟨4645343,4867585⟩,
  ⟨4644981,4867238⟩,
  ⟨4644619,4866892⟩,
  ⟨4644258,4866545⟩,
  ⟨4643896,4866199⟩,
  ⟨4643536,4865853⟩,
  ⟨4643175,4865508⟩,
  ⟨4642815,4865162⟩,
  ⟨4642455,4864817⟩,
  ⟨4642095,4864473⟩,
  ⟨4641736,4864128⟩,
  ⟨4641376,4863784⟩,
  ⟨4641018,4863440⟩
]

theorem screenA387000Block01120_01152 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01120 screenA387000Boundary01152 screenA387000Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 1120 screenA387000Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows01152_01184 : List CellEndpoint := [
  ⟨4640659,4863096⟩,
  ⟨4640301,4862753⟩,
  ⟨4639943,4862410⟩,
  ⟨4639585,4862067⟩,
  ⟨4639228,4861725⟩,
  ⟨4638871,4861382⟩,
  ⟨4638514,4861040⟩,
  ⟨4638157,4860699⟩,
  ⟨4637801,4860357⟩,
  ⟨4637445,4860016⟩,
  ⟨4637089,4859675⟩,
  ⟨4636734,4859334⟩,
  ⟨4636378,4858994⟩,
  ⟨4636024,4858654⟩,
  ⟨4635669,4858314⟩,
  ⟨4635315,4857975⟩,
  ⟨4634961,4857635⟩,
  ⟨4634607,4857296⟩,
  ⟨4634253,4856958⟩,
  ⟨4633900,4856619⟩,
  ⟨4633547,4856281⟩,
  ⟨4633195,4855943⟩,
  ⟨4632842,4855605⟩,
  ⟨4632490,4855268⟩,
  ⟨4632138,4854931⟩,
  ⟨4631787,4854594⟩,
  ⟨4631435,4854257⟩,
  ⟨4631084,4853921⟩,
  ⟨4630734,4853585⟩,
  ⟨4630383,4853249⟩,
  ⟨4630033,4852913⟩,
  ⟨4629683,4852578⟩
]

theorem screenA387000Block01152_01184 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01152 screenA387000Boundary01184 screenA387000Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 1152 screenA387000Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows01184_01216 : List CellEndpoint := [
  ⟨4629333,4852243⟩,
  ⟨4628984,4851908⟩,
  ⟨4628635,4851574⟩,
  ⟨4628286,4851239⟩,
  ⟨4627937,4850905⟩,
  ⟨4627589,4850572⟩,
  ⟨4627241,4850238⟩,
  ⟨4626893,4849905⟩,
  ⟨4626546,4849572⟩,
  ⟨4626198,4849239⟩,
  ⟨4625851,4848907⟩,
  ⟨4625505,4848575⟩,
  ⟨4625158,4848243⟩,
  ⟨4624812,4847911⟩,
  ⟨4624466,4847580⟩,
  ⟨4624121,4847248⟩,
  ⟨4623775,4846918⟩,
  ⟨4623430,4846587⟩,
  ⟨4623085,4846256⟩,
  ⟨4622741,4845926⟩,
  ⟨4622396,4845596⟩,
  ⟨4622052,4845267⟩,
  ⟨4621708,4844937⟩,
  ⟨4621365,4844608⟩,
  ⟨4621022,4844279⟩,
  ⟨4620679,4843951⟩,
  ⟨4620336,4843622⟩,
  ⟨4619993,4843294⟩,
  ⟨4619651,4842966⟩,
  ⟨4619309,4842639⟩,
  ⟨4618967,4842311⟩,
  ⟨4618626,4841984⟩
]

theorem screenA387000Block01184_01216 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01184 screenA387000Boundary01216 screenA387000Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 1184 screenA387000Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows01216_01248 : List CellEndpoint := [
  ⟨4618285,4841657⟩,
  ⟨4617944,4841331⟩,
  ⟨4617603,4841004⟩,
  ⟨4617263,4840678⟩,
  ⟨4616922,4840352⟩,
  ⟨4616582,4840027⟩,
  ⟨4616243,4839701⟩,
  ⟨4615903,4839376⟩,
  ⟨4615564,4839051⟩,
  ⟨4615225,4838727⟩,
  ⟨4614887,4838402⟩,
  ⟨4614548,4838078⟩,
  ⟨4614210,4837754⟩,
  ⟨4613872,4837430⟩,
  ⟨4613535,4837107⟩,
  ⟨4613197,4836784⟩,
  ⟨4612860,4836461⟩,
  ⟨4612523,4836138⟩,
  ⟨4612186,4835815⟩,
  ⟨4611850,4835493⟩,
  ⟨4611514,4835171⟩,
  ⟨4611178,4834850⟩,
  ⟨4610842,4834528⟩,
  ⟨4610507,4834207⟩,
  ⟨4610172,4833886⟩,
  ⟨4609837,4833565⟩,
  ⟨4609502,4833244⟩,
  ⟨4609168,4832924⟩,
  ⟨4608834,4832604⟩,
  ⟨4608500,4832284⟩,
  ⟨4608166,4831965⟩,
  ⟨4607833,4831645⟩
]

theorem screenA387000Block01216_01248 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01216 screenA387000Boundary01248 screenA387000Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 1216 screenA387000Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows01248_01280 : List CellEndpoint := [
  ⟨4607499,4831326⟩,
  ⟨4607166,4831007⟩,
  ⟨4606834,4830688⟩,
  ⟨4606501,4830370⟩,
  ⟨4606169,4830052⟩,
  ⟨4605837,4829734⟩,
  ⟨4605505,4829416⟩,
  ⟨4605174,4829099⟩,
  ⟨4604843,4828781⟩,
  ⟨4604512,4828464⟩,
  ⟨4604181,4828148⟩,
  ⟨4603850,4827831⟩,
  ⟨4603520,4827515⟩,
  ⟨4603190,4827199⟩,
  ⟨4602860,4826883⟩,
  ⟨4602531,4826567⟩,
  ⟨4602201,4826252⟩,
  ⟨4601872,4825937⟩,
  ⟨4601543,4825622⟩,
  ⟨4601215,4825307⟩,
  ⟨4600886,4824992⟩,
  ⟨4600558,4824678⟩,
  ⟨4600230,4824364⟩,
  ⟨4599903,4824050⟩,
  ⟨4599575,4823737⟩,
  ⟨4599248,4823424⟩,
  ⟨4598921,4823110⟩,
  ⟨4598595,4822798⟩,
  ⟨4598268,4822485⟩,
  ⟨4597942,4822172⟩,
  ⟨4597616,4821860⟩,
  ⟨4597290,4821548⟩
]

theorem screenA387000Block01248_01280 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01248 screenA387000Boundary01280 screenA387000Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 1248 screenA387000Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows01280_01312 : List CellEndpoint := [
  ⟨4596964,4821236⟩,
  ⟨4596639,4820925⟩,
  ⟨4596314,4820614⟩,
  ⟨4595989,4820303⟩,
  ⟨4595665,4819992⟩,
  ⟨4595340,4819681⟩,
  ⟨4595016,4819371⟩,
  ⟨4594692,4819060⟩,
  ⟨4594368,4818751⟩,
  ⟨4594045,4818441⟩,
  ⟨4593722,4818131⟩,
  ⟨4593399,4817822⟩,
  ⟨4593076,4817513⟩,
  ⟨4592753,4817204⟩,
  ⟨4592431,4816895⟩,
  ⟨4592109,4816587⟩,
  ⟨4591787,4816279⟩,
  ⟨4591466,4815971⟩,
  ⟨4591144,4815663⟩,
  ⟨4590823,4815355⟩,
  ⟨4590502,4815048⟩,
  ⟨4590181,4814741⟩,
  ⟨4589861,4814434⟩,
  ⟨4589540,4814127⟩,
  ⟨4589220,4813821⟩,
  ⟨4588901,4813515⟩,
  ⟨4588581,4813209⟩,
  ⟨4588262,4812903⟩,
  ⟨4587942,4812597⟩,
  ⟨4587623,4812292⟩,
  ⟨4587305,4811987⟩,
  ⟨4586986,4811682⟩
]

theorem screenA387000Block01280_01312 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01280 screenA387000Boundary01312 screenA387000Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 1280 screenA387000Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows01312_01344 : List CellEndpoint := [
  ⟨4586668,4811377⟩,
  ⟨4586350,4811073⟩,
  ⟨4586032,4810768⟩,
  ⟨4585715,4810464⟩,
  ⟨4585397,4810160⟩,
  ⟨4585080,4809857⟩,
  ⟨4584763,4809553⟩,
  ⟨4584446,4809250⟩,
  ⟨4584130,4808947⟩,
  ⟨4583814,4808644⟩,
  ⟨4583497,4808342⟩,
  ⟨4583182,4808039⟩,
  ⟨4582866,4807737⟩,
  ⟨4582551,4807435⟩,
  ⟨4582235,4807133⟩,
  ⟨4581920,4806832⟩,
  ⟨4581606,4806530⟩,
  ⟨4581291,4806229⟩,
  ⟨4580977,4805928⟩,
  ⟨4580663,4805628⟩,
  ⟨4580349,4805327⟩,
  ⟨4580035,4805027⟩,
  ⟨4579722,4804727⟩,
  ⟨4579408,4804427⟩,
  ⟨4579095,4804127⟩,
  ⟨4578783,4803828⟩,
  ⟨4578470,4803529⟩,
  ⟨4578158,4803230⟩,
  ⟨4577845,4802931⟩,
  ⟨4577534,4802632⟩,
  ⟨4577222,4802334⟩,
  ⟨4576910,4802035⟩
]

theorem screenA387000Block01312_01344 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01312 screenA387000Boundary01344 screenA387000Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 1312 screenA387000Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows01344_01376 : List CellEndpoint := [
  ⟨4576599,4801737⟩,
  ⟨4576288,4801440⟩,
  ⟨4575977,4801142⟩,
  ⟨4575666,4800845⟩,
  ⟨4575356,4800547⟩,
  ⟨4575045,4800250⟩,
  ⟨4574735,4799954⟩,
  ⟨4574426,4799657⟩,
  ⟨4574116,4799361⟩,
  ⟨4573806,4799064⟩,
  ⟨4573497,4798768⟩,
  ⟨4573188,4798473⟩,
  ⟨4572879,4798177⟩,
  ⟨4572571,4797882⟩,
  ⟨4572262,4797586⟩,
  ⟨4571954,4797291⟩,
  ⟨4571646,4796997⟩,
  ⟨4571339,4796702⟩,
  ⟨4571031,4796408⟩,
  ⟨4570724,4796113⟩,
  ⟨4570417,4795819⟩,
  ⟨4570110,4795526⟩,
  ⟨4569803,4795232⟩,
  ⟨4569496,4794939⟩,
  ⟨4569190,4794646⟩,
  ⟨4568884,4794353⟩,
  ⟨4568578,4794060⟩,
  ⟨4568272,4793767⟩,
  ⟨4567967,4793475⟩,
  ⟨4567661,4793183⟩,
  ⟨4567356,4792891⟩,
  ⟨4567052,4792599⟩
]

theorem screenA387000Block01344_01376 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01344 screenA387000Boundary01376 screenA387000Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 1344 screenA387000Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows01376_01408 : List CellEndpoint := [
  ⟨4566747,4792307⟩,
  ⟨4566442,4792016⟩,
  ⟨4566138,4791724⟩,
  ⟨4565834,4791433⟩,
  ⟨4565530,4791143⟩,
  ⟨4565226,4790852⟩,
  ⟨4564923,4790561⟩,
  ⟨4564620,4790271⟩,
  ⟨4564317,4789981⟩,
  ⟨4564014,4789691⟩,
  ⟨4563711,4789402⟩,
  ⟨4563409,4789112⟩,
  ⟨4563106,4788823⟩,
  ⟨4562804,4788534⟩,
  ⟨4562502,4788245⟩,
  ⟨4562201,4787956⟩,
  ⟨4561899,4787668⟩,
  ⟨4561598,4787379⟩,
  ⟨4561297,4787091⟩,
  ⟨4560996,4786803⟩,
  ⟨4560695,4786515⟩,
  ⟨4560395,4786228⟩,
  ⟨4560094,4785940⟩,
  ⟨4559794,4785653⟩,
  ⟨4559494,4785366⟩,
  ⟨4559195,4785079⟩,
  ⟨4558895,4784793⟩,
  ⟨4558596,4784506⟩,
  ⟨4558297,4784220⟩,
  ⟨4557998,4783934⟩,
  ⟨4557699,4783648⟩,
  ⟨4557400,4783362⟩
]

theorem screenA387000Block01376_01408 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01376 screenA387000Boundary01408 screenA387000Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 1376 screenA387000Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows01408_01440 : List CellEndpoint := [
  ⟨4557102,4783077⟩,
  ⟨4556804,4782792⟩,
  ⟨4556506,4782506⟩,
  ⟨4556208,4782222⟩,
  ⟨4555911,4781937⟩,
  ⟨4555613,4781652⟩,
  ⟨4555316,4781368⟩,
  ⟨4555019,4781084⟩,
  ⟨4554722,4780800⟩,
  ⟨4554426,4780516⟩,
  ⟨4554129,4780232⟩,
  ⟨4553833,4779949⟩,
  ⟨4553537,4779665⟩,
  ⟨4553241,4779382⟩,
  ⟨4552945,4779099⟩,
  ⟨4552650,4778817⟩,
  ⟨4552355,4778534⟩,
  ⟨4552060,4778252⟩,
  ⟨4551765,4777970⟩,
  ⟨4551470,4777688⟩,
  ⟨4551175,4777406⟩,
  ⟨4550881,4777124⟩,
  ⟨4550587,4776843⟩,
  ⟨4550293,4776561⟩,
  ⟨4549999,4776280⟩,
  ⟨4549706,4775999⟩,
  ⟨4549412,4775719⟩,
  ⟨4549119,4775438⟩,
  ⟨4548826,4775158⟩,
  ⟨4548533,4774878⟩,
  ⟨4548241,4774598⟩,
  ⟨4547948,4774318⟩
]

theorem screenA387000Block01408_01440 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01408 screenA387000Boundary01440 screenA387000Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 1408 screenA387000Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows01440_01472 : List CellEndpoint := [
  ⟨4547656,4774038⟩,
  ⟨4547364,4773759⟩,
  ⟨4547072,4773479⟩,
  ⟨4546780,4773200⟩,
  ⟨4546489,4772921⟩,
  ⟨4546197,4772643⟩,
  ⟨4545906,4772364⟩,
  ⟨4545615,4772086⟩,
  ⟨4545324,4771807⟩,
  ⟨4545034,4771529⟩,
  ⟨4544743,4771252⟩,
  ⟨4544453,4770974⟩,
  ⟨4544163,4770696⟩,
  ⟨4543873,4770419⟩,
  ⟨4543583,4770142⟩,
  ⟨4543294,4769865⟩,
  ⟨4543004,4769588⟩,
  ⟨4542715,4769311⟩,
  ⟨4542426,4769035⟩,
  ⟨4542138,4768759⟩,
  ⟨4541849,4768483⟩,
  ⟨4541560,4768207⟩,
  ⟨4541272,4767931⟩,
  ⟨4540984,4767655⟩,
  ⟨4540696,4767380⟩,
  ⟨4540409,4767105⟩,
  ⟨4540121,4766830⟩,
  ⟨4539834,4766555⟩,
  ⟨4539546,4766280⟩,
  ⟨4539259,4766005⟩,
  ⟨4538973,4765731⟩,
  ⟨4538686,4765457⟩
]

theorem screenA387000Block01440_01472 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01440 screenA387000Boundary01472 screenA387000Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 1440 screenA387000Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows01472_01504 : List CellEndpoint := [
  ⟨4538400,4765183⟩,
  ⟨4538113,4764909⟩,
  ⟨4537827,4764635⟩,
  ⟨4537541,4764362⟩,
  ⟨4537255,4764088⟩,
  ⟨4536970,4763815⟩,
  ⟨4536684,4763542⟩,
  ⟨4536399,4763269⟩,
  ⟨4536114,4762997⟩,
  ⟨4535829,4762724⟩,
  ⟨4535545,4762452⟩,
  ⟨4535260,4762180⟩,
  ⟨4534976,4761908⟩,
  ⟨4534692,4761636⟩,
  ⟨4534408,4761364⟩,
  ⟨4534124,4761093⟩,
  ⟨4533840,4760821⟩,
  ⟨4533557,4760550⟩,
  ⟨4533273,4760279⟩,
  ⟨4532990,4760008⟩,
  ⟨4532707,4759738⟩,
  ⟨4532424,4759467⟩,
  ⟨4532142,4759197⟩,
  ⟨4531859,4758927⟩,
  ⟨4531577,4758657⟩,
  ⟨4531295,4758387⟩,
  ⟨4531013,4758117⟩,
  ⟨4530731,4757848⟩,
  ⟨4530450,4757579⟩,
  ⟨4530168,4757309⟩,
  ⟨4529887,4757040⟩,
  ⟨4529606,4756772⟩
]

theorem screenA387000Block01472_01504 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01472 screenA387000Boundary01504 screenA387000Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 1472 screenA387000Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows01504_01536 : List CellEndpoint := [
  ⟨4529325,4756503⟩,
  ⟨4529045,4756235⟩,
  ⟨4528764,4755966⟩,
  ⟨4528484,4755698⟩,
  ⟨4528203,4755430⟩,
  ⟨4527923,4755162⟩,
  ⟨4527644,4754895⟩,
  ⟨4527364,4754627⟩,
  ⟨4527084,4754360⟩,
  ⟨4526805,4754092⟩,
  ⟨4526526,4753825⟩,
  ⟨4526247,4753559⟩,
  ⟨4525968,4753292⟩,
  ⟨4525689,4753025⟩,
  ⟨4525411,4752759⟩,
  ⟨4525132,4752493⟩,
  ⟨4524854,4752227⟩,
  ⟨4524576,4751961⟩,
  ⟨4524298,4751695⟩,
  ⟨4524021,4751430⟩,
  ⟨4523743,4751164⟩,
  ⟨4523466,4750899⟩,
  ⟨4523189,4750634⟩,
  ⟨4522912,4750369⟩,
  ⟨4522635,4750104⟩,
  ⟨4522358,4749840⟩,
  ⟨4522081,4749575⟩,
  ⟨4521805,4749311⟩,
  ⟨4521529,4749047⟩,
  ⟨4521253,4748783⟩,
  ⟨4520977,4748519⟩,
  ⟨4520701,4748255⟩
]

theorem screenA387000Block01504_01536 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01504 screenA387000Boundary01536 screenA387000Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 1504 screenA387000Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows01024_01088 : List CellEndpoint := screenA387000Rows01024_01056++screenA387000Rows01056_01088
theorem screenA387000Block01024_01088 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01024 screenA387000Boundary01088 screenA387000Rows01024_01088 :=
  screenA387000Block01024_01056.append screenA387000Block01056_01088

def screenA387000Rows01088_01152 : List CellEndpoint := screenA387000Rows01088_01120++screenA387000Rows01120_01152
theorem screenA387000Block01088_01152 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01088 screenA387000Boundary01152 screenA387000Rows01088_01152 :=
  screenA387000Block01088_01120.append screenA387000Block01120_01152

def screenA387000Rows01024_01152 : List CellEndpoint := screenA387000Rows01024_01088++screenA387000Rows01088_01152
theorem screenA387000Block01024_01152 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01024 screenA387000Boundary01152 screenA387000Rows01024_01152 :=
  screenA387000Block01024_01088.append screenA387000Block01088_01152

def screenA387000Rows01152_01216 : List CellEndpoint := screenA387000Rows01152_01184++screenA387000Rows01184_01216
theorem screenA387000Block01152_01216 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01152 screenA387000Boundary01216 screenA387000Rows01152_01216 :=
  screenA387000Block01152_01184.append screenA387000Block01184_01216

def screenA387000Rows01216_01280 : List CellEndpoint := screenA387000Rows01216_01248++screenA387000Rows01248_01280
theorem screenA387000Block01216_01280 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01216 screenA387000Boundary01280 screenA387000Rows01216_01280 :=
  screenA387000Block01216_01248.append screenA387000Block01248_01280

def screenA387000Rows01152_01280 : List CellEndpoint := screenA387000Rows01152_01216++screenA387000Rows01216_01280
theorem screenA387000Block01152_01280 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01152 screenA387000Boundary01280 screenA387000Rows01152_01280 :=
  screenA387000Block01152_01216.append screenA387000Block01216_01280

def screenA387000Rows01024_01280 : List CellEndpoint := screenA387000Rows01024_01152++screenA387000Rows01152_01280
theorem screenA387000Block01024_01280 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01024 screenA387000Boundary01280 screenA387000Rows01024_01280 :=
  screenA387000Block01024_01152.append screenA387000Block01152_01280

def screenA387000Rows01280_01344 : List CellEndpoint := screenA387000Rows01280_01312++screenA387000Rows01312_01344
theorem screenA387000Block01280_01344 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01280 screenA387000Boundary01344 screenA387000Rows01280_01344 :=
  screenA387000Block01280_01312.append screenA387000Block01312_01344

def screenA387000Rows01344_01408 : List CellEndpoint := screenA387000Rows01344_01376++screenA387000Rows01376_01408
theorem screenA387000Block01344_01408 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01344 screenA387000Boundary01408 screenA387000Rows01344_01408 :=
  screenA387000Block01344_01376.append screenA387000Block01376_01408

def screenA387000Rows01280_01408 : List CellEndpoint := screenA387000Rows01280_01344++screenA387000Rows01344_01408
theorem screenA387000Block01280_01408 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01280 screenA387000Boundary01408 screenA387000Rows01280_01408 :=
  screenA387000Block01280_01344.append screenA387000Block01344_01408

def screenA387000Rows01408_01472 : List CellEndpoint := screenA387000Rows01408_01440++screenA387000Rows01440_01472
theorem screenA387000Block01408_01472 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01408 screenA387000Boundary01472 screenA387000Rows01408_01472 :=
  screenA387000Block01408_01440.append screenA387000Block01440_01472

def screenA387000Rows01472_01536 : List CellEndpoint := screenA387000Rows01472_01504++screenA387000Rows01504_01536
theorem screenA387000Block01472_01536 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01472 screenA387000Boundary01536 screenA387000Rows01472_01536 :=
  screenA387000Block01472_01504.append screenA387000Block01504_01536

def screenA387000Rows01408_01536 : List CellEndpoint := screenA387000Rows01408_01472++screenA387000Rows01472_01536
theorem screenA387000Block01408_01536 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01408 screenA387000Boundary01536 screenA387000Rows01408_01536 :=
  screenA387000Block01408_01472.append screenA387000Block01472_01536

def screenA387000Rows01280_01536 : List CellEndpoint := screenA387000Rows01280_01408++screenA387000Rows01408_01536
theorem screenA387000Block01280_01536 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01280 screenA387000Boundary01536 screenA387000Rows01280_01536 :=
  screenA387000Block01280_01408.append screenA387000Block01408_01536

def screenA387000Rows01024_01536 : List CellEndpoint := screenA387000Rows01024_01280++screenA387000Rows01280_01536
theorem screenA387000Block01024_01536 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01024 screenA387000Boundary01536 screenA387000Rows01024_01536 :=
  screenA387000Block01024_01280.append screenA387000Block01280_01536

end V8.RealModel.ScreenGrid
