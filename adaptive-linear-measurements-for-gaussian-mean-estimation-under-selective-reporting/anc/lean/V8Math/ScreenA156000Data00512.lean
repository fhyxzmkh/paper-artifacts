import V8Math.ScreenA156000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA156000Rows00512_00544 : List CellEndpoint := [
  ⟨4775681,4992943⟩,
  ⟨4774897,4992189⟩,
  ⟨4774115,4991437⟩,
  ⟨4773334,4990686⟩,
  ⟨4772555,4989937⟩,
  ⟨4771776,4989189⟩,
  ⟨4771000,4988442⟩,
  ⟨4770224,4987697⟩,
  ⟨4769450,4986953⟩,
  ⟨4768677,4986210⟩,
  ⟨4767906,4985469⟩,
  ⟨4767136,4984728⟩,
  ⟨4766368,4983990⟩,
  ⟨4765600,4983252⟩,
  ⟨4764834,4982516⟩,
  ⟨4764070,4981781⟩,
  ⟨4763307,4981048⟩,
  ⟨4762545,4980315⟩,
  ⟨4761784,4979584⟩,
  ⟨4761025,4978855⟩,
  ⟨4760267,4978126⟩,
  ⟨4759510,4977399⟩,
  ⟨4758755,4976673⟩,
  ⟨4758001,4975948⟩,
  ⟨4757248,4975225⟩,
  ⟨4756497,4974503⟩,
  ⟨4755747,4973782⟩,
  ⟨4754998,4973062⟩,
  ⟨4754250,4972344⟩,
  ⟨4753504,4971627⟩,
  ⟨4752759,4970911⟩,
  ⟨4752015,4970196⟩
]

theorem screenA156000Block00512_00544 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00512 screenA156000Boundary00544 screenA156000Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 512 screenA156000Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows00544_00576 : List CellEndpoint := [
  ⟨4751272,4969482⟩,
  ⟨4750531,4968770⟩,
  ⟨4749791,4968059⟩,
  ⟨4749052,4967349⟩,
  ⟨4748315,4966641⟩,
  ⟨4747578,4965933⟩,
  ⟨4746843,4965227⟩,
  ⟨4746109,4964522⟩,
  ⟨4745377,4963818⟩,
  ⟨4744645,4963115⟩,
  ⟨4743915,4962413⟩,
  ⟨4743186,4961713⟩,
  ⟨4742458,4961014⟩,
  ⟨4741732,4960316⟩,
  ⟨4741006,4959619⟩,
  ⟨4740282,4958923⟩,
  ⟨4739559,4958229⟩,
  ⟨4738837,4957535⟩,
  ⟨4738117,4956843⟩,
  ⟨4737397,4956152⟩,
  ⟨4736679,4955462⟩,
  ⟨4735962,4954773⟩,
  ⟨4735246,4954085⟩,
  ⟨4734531,4953398⟩,
  ⟨4733817,4952713⟩,
  ⟨4733105,4952029⟩,
  ⟨4732394,4951345⟩,
  ⟨4731684,4950663⟩,
  ⟨4730974,4949982⟩,
  ⟨4730267,4949302⟩,
  ⟨4729560,4948623⟩,
  ⟨4728854,4947946⟩
]

theorem screenA156000Block00544_00576 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00544 screenA156000Boundary00576 screenA156000Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 544 screenA156000Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows00576_00608 : List CellEndpoint := [
  ⟨4728150,4947269⟩,
  ⟨4727446,4946593⟩,
  ⟨4726744,4945919⟩,
  ⟨4726043,4945245⟩,
  ⟨4725343,4944573⟩,
  ⟨4724644,4943902⟩,
  ⟨4723946,4943232⟩,
  ⟨4723249,4942562⟩,
  ⟨4722554,4941894⟩,
  ⟨4721859,4941227⟩,
  ⟨4721166,4940561⟩,
  ⟨4720473,4939897⟩,
  ⟨4719782,4939233⟩,
  ⟨4719092,4938570⟩,
  ⟨4718403,4937908⟩,
  ⟨4717715,4937247⟩,
  ⟨4717028,4936588⟩,
  ⟨4716342,4935929⟩,
  ⟨4715657,4935271⟩,
  ⟨4714973,4934615⟩,
  ⟨4714290,4933959⟩,
  ⟨4713609,4933305⟩,
  ⟨4712928,4932651⟩,
  ⟨4712249,4931999⟩,
  ⟨4711570,4931347⟩,
  ⟨4710892,4930697⟩,
  ⟨4710216,4930047⟩,
  ⟨4709540,4929399⟩,
  ⟨4708866,4928751⟩,
  ⟨4708193,4928104⟩,
  ⟨4707520,4927459⟩,
  ⟨4706849,4926814⟩
]

theorem screenA156000Block00576_00608 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00576 screenA156000Boundary00608 screenA156000Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 576 screenA156000Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows00608_00640 : List CellEndpoint := [
  ⟨4706179,4926171⟩,
  ⟨4705509,4925528⟩,
  ⟨4704841,4924887⟩,
  ⟨4704174,4924246⟩,
  ⟨4703507,4923606⟩,
  ⟨4702842,4922967⟩,
  ⟨4702178,4922330⟩,
  ⟨4701514,4921693⟩,
  ⟨4700852,4921057⟩,
  ⟨4700191,4920422⟩,
  ⟨4699530,4919788⟩,
  ⟨4698871,4919155⟩,
  ⟨4698212,4918523⟩,
  ⟨4697555,4917892⟩,
  ⟨4696899,4917262⟩,
  ⟨4696243,4916633⟩,
  ⟨4695589,4916005⟩,
  ⟨4694935,4915377⟩,
  ⟨4694282,4914751⟩,
  ⟨4693631,4914125⟩,
  ⟨4692980,4913501⟩,
  ⟨4692330,4912877⟩,
  ⟨4691681,4912254⟩,
  ⟨4691034,4911633⟩,
  ⟨4690387,4911012⟩,
  ⟨4689741,4910392⟩,
  ⟨4689096,4909773⟩,
  ⟨4688452,4909154⟩,
  ⟨4687808,4908537⟩,
  ⟨4687166,4907921⟩,
  ⟨4686525,4907305⟩,
  ⟨4685884,4906691⟩
]

theorem screenA156000Block00608_00640 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00608 screenA156000Boundary00640 screenA156000Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 608 screenA156000Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows00640_00672 : List CellEndpoint := [
  ⟨4685245,4906077⟩,
  ⟨4684606,4905464⟩,
  ⟨4683969,4904852⟩,
  ⟨4683332,4904241⟩,
  ⟨4682696,4903631⟩,
  ⟨4682061,4903022⟩,
  ⟨4681427,4902413⟩,
  ⟨4680794,4901806⟩,
  ⟨4680162,4901199⟩,
  ⟨4679530,4900593⟩,
  ⟨4678900,4899988⟩,
  ⟨4678270,4899384⟩,
  ⟨4677642,4898781⟩,
  ⟨4677014,4898179⟩,
  ⟨4676387,4897577⟩,
  ⟨4675761,4896976⟩,
  ⟨4675136,4896377⟩,
  ⟨4674512,4895778⟩,
  ⟨4673888,4895179⟩,
  ⟨4673266,4894582⟩,
  ⟨4672644,4893986⟩,
  ⟨4672023,4893390⟩,
  ⟨4671403,4892795⟩,
  ⟨4670784,4892201⟩,
  ⟨4670166,4891608⟩,
  ⟨4669548,4891016⟩,
  ⟨4668932,4890424⟩,
  ⟨4668316,4889834⟩,
  ⟨4667701,4889244⟩,
  ⟨4667087,4888655⟩,
  ⟨4666474,4888067⟩,
  ⟨4665862,4887479⟩
]

theorem screenA156000Block00640_00672 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00640 screenA156000Boundary00672 screenA156000Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 640 screenA156000Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows00672_00704 : List CellEndpoint := [
  ⟨4665251,4886893⟩,
  ⟨4664640,4886307⟩,
  ⟨4664030,4885722⟩,
  ⟨4663421,4885138⟩,
  ⟨4662813,4884554⟩,
  ⟨4662206,4883972⟩,
  ⟨4661599,4883390⟩,
  ⟨4660993,4882809⟩,
  ⟨4660389,4882229⟩,
  ⟨4659785,4881649⟩,
  ⟨4659181,4881071⟩,
  ⟨4658579,4880493⟩,
  ⟨4657977,4879916⟩,
  ⟨4657376,4879339⟩,
  ⟨4656776,4878764⟩,
  ⟨4656177,4878189⟩,
  ⟨4655579,4877615⟩,
  ⟨4654981,4877042⟩,
  ⟨4654384,4876470⟩,
  ⟨4653788,4875898⟩,
  ⟨4653193,4875327⟩,
  ⟨4652599,4874757⟩,
  ⟨4652005,4874188⟩,
  ⟨4651412,4873619⟩,
  ⟨4650820,4873051⟩,
  ⟨4650229,4872484⟩,
  ⟨4649638,4871918⟩,
  ⟨4649048,4871352⟩,
  ⟨4648459,4870787⟩,
  ⟨4647871,4870223⟩,
  ⟨4647284,4869660⟩,
  ⟨4646697,4869097⟩
]

theorem screenA156000Block00672_00704 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00672 screenA156000Boundary00704 screenA156000Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 672 screenA156000Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows00704_00736 : List CellEndpoint := [
  ⟨4646111,4868535⟩,
  ⟨4645526,4867974⟩,
  ⟨4644942,4867414⟩,
  ⟨4644358,4866854⟩,
  ⟨4643775,4866295⟩,
  ⟨4643193,4865737⟩,
  ⟨4642612,4865179⟩,
  ⟨4642031,4864623⟩,
  ⟨4641451,4864067⟩,
  ⟨4640872,4863511⟩,
  ⟨4640294,4862957⟩,
  ⟨4639716,4862403⟩,
  ⟨4639139,4861850⟩,
  ⟨4638563,4861297⟩,
  ⟨4637987,4860746⟩,
  ⟨4637413,4860195⟩,
  ⟨4636839,4859644⟩,
  ⟨4636265,4859095⟩,
  ⟨4635693,4858546⟩,
  ⟨4635121,4857998⟩,
  ⟨4634550,4857450⟩,
  ⟨4633980,4856903⟩,
  ⟨4633410,4856357⟩,
  ⟨4632841,4855812⟩,
  ⟨4632273,4855267⟩,
  ⟨4631706,4854723⟩,
  ⟨4631139,4854180⟩,
  ⟨4630573,4853637⟩,
  ⟨4630008,4853095⟩,
  ⟨4629443,4852554⟩,
  ⟨4628879,4852013⟩,
  ⟨4628316,4851473⟩
]

theorem screenA156000Block00704_00736 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00704 screenA156000Boundary00736 screenA156000Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 704 screenA156000Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows00736_00768 : List CellEndpoint := [
  ⟨4627753,4850934⟩,
  ⟨4627191,4850395⟩,
  ⟨4626630,4849857⟩,
  ⟨4626070,4849320⟩,
  ⟨4625510,4848784⟩,
  ⟨4624951,4848248⟩,
  ⟨4624393,4847713⟩,
  ⟨4623835,4847178⟩,
  ⟨4623278,4846644⟩,
  ⟨4622722,4846111⟩,
  ⟨4622166,4845578⟩,
  ⟨4621611,4845047⟩,
  ⟨4621057,4844515⟩,
  ⟨4620504,4843985⟩,
  ⟨4619951,4843455⟩,
  ⟨4619398,4842925⟩,
  ⟨4618847,4842397⟩,
  ⟨4618296,4841869⟩,
  ⟨4617746,4841342⟩,
  ⟨4617196,4840815⟩,
  ⟨4616647,4840289⟩,
  ⟨4616099,4839763⟩,
  ⟨4615552,4839239⟩,
  ⟨4615005,4838715⟩,
  ⟨4614459,4838191⟩,
  ⟨4613913,4837668⟩,
  ⟨4613368,4837146⟩,
  ⟨4612824,4836624⟩,
  ⟨4612280,4836103⟩,
  ⟨4611737,4835583⟩,
  ⟨4611195,4835063⟩,
  ⟨4610653,4834544⟩
]

theorem screenA156000Block00736_00768 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00736 screenA156000Boundary00768 screenA156000Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 736 screenA156000Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows00768_00800 : List CellEndpoint := [
  ⟨4610112,4834026⟩,
  ⟨4609572,4833508⟩,
  ⟨4609032,4832991⟩,
  ⟨4608493,4832474⟩,
  ⟨4607955,4831958⟩,
  ⟨4607417,4831443⟩,
  ⟨4606880,4830928⟩,
  ⟨4606343,4830414⟩,
  ⟨4605808,4829901⟩,
  ⟨4605272,4829388⟩,
  ⟨4604738,4828876⟩,
  ⟨4604204,4828364⟩,
  ⟨4603670,4827853⟩,
  ⟨4603138,4827342⟩,
  ⟨4602605,4826833⟩,
  ⟨4602074,4826323⟩,
  ⟨4601543,4825815⟩,
  ⟨4601013,4825307⟩,
  ⟨4600483,4824799⟩,
  ⟨4599954,4824292⟩,
  ⟨4599426,4823786⟩,
  ⟨4598898,4823280⟩,
  ⟨4598371,4822775⟩,
  ⟨4597844,4822271⟩,
  ⟨4597318,4821767⟩,
  ⟨4596793,4821263⟩,
  ⟨4596268,4820761⟩,
  ⟨4595744,4820259⟩,
  ⟨4595220,4819757⟩,
  ⟨4594698,4819256⟩,
  ⟨4594175,4818756⟩,
  ⟨4593653,4818256⟩
]

theorem screenA156000Block00768_00800 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00768 screenA156000Boundary00800 screenA156000Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 768 screenA156000Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows00800_00832 : List CellEndpoint := [
  ⟨4593132,4817757⟩,
  ⟨4592612,4817258⟩,
  ⟨4592092,4816760⟩,
  ⟨4591572,4816262⟩,
  ⟨4591054,4815765⟩,
  ⟨4590535,4815269⟩,
  ⟨4590018,4814773⟩,
  ⟨4589501,4814278⟩,
  ⟨4588984,4813783⟩,
  ⟨4588469,4813289⟩,
  ⟨4587953,4812796⟩,
  ⟨4587439,4812303⟩,
  ⟨4586925,4811810⟩,
  ⟨4586411,4811318⟩,
  ⟨4585898,4810827⟩,
  ⟨4585386,4810336⟩,
  ⟨4584874,4809846⟩,
  ⟨4584363,4809356⟩,
  ⟨4583852,4808867⟩,
  ⟨4583342,4808379⟩,
  ⟨4582833,4807891⟩,
  ⟨4582324,4807403⟩,
  ⟨4581815,4806916⟩,
  ⟨4581308,4806430⟩,
  ⟨4580800,4805944⟩,
  ⟨4580294,4805459⟩,
  ⟨4579788,4804974⟩,
  ⟨4579282,4804490⟩,
  ⟨4578777,4804006⟩,
  ⟨4578273,4803523⟩,
  ⟨4577769,4803041⟩,
  ⟨4577265,4802559⟩
]

theorem screenA156000Block00800_00832 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00800 screenA156000Boundary00832 screenA156000Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 800 screenA156000Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows00832_00864 : List CellEndpoint := [
  ⟨4576763,4802077⟩,
  ⟨4576260,4801596⟩,
  ⟨4575759,4801116⟩,
  ⟨4575258,4800636⟩,
  ⟨4574757,4800157⟩,
  ⟨4574257,4799678⟩,
  ⟨4573758,4799199⟩,
  ⟨4573259,4798722⟩,
  ⟨4572760,4798244⟩,
  ⟨4572262,4797768⟩,
  ⟨4571765,4797291⟩,
  ⟨4571268,4796816⟩,
  ⟨4570772,4796341⟩,
  ⟨4570277,4795866⟩,
  ⟨4569781,4795392⟩,
  ⟨4569287,4794918⟩,
  ⟨4568793,4794445⟩,
  ⟨4568299,4793972⟩,
  ⟨4567806,4793500⟩,
  ⟨4567314,4793029⟩,
  ⟨4566822,4792558⟩,
  ⟨4566330,4792087⟩,
  ⟨4565839,4791617⟩,
  ⟨4565349,4791148⟩,
  ⟨4564859,4790679⟩,
  ⟨4564370,4790210⟩,
  ⟨4563881,4789742⟩,
  ⟨4563393,4789275⟩,
  ⟨4562905,4788808⟩,
  ⟨4562418,4788341⟩,
  ⟨4561931,4787875⟩,
  ⟨4561445,4787410⟩
]

theorem screenA156000Block00832_00864 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00832 screenA156000Boundary00864 screenA156000Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 832 screenA156000Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows00864_00896 : List CellEndpoint := [
  ⟨4560959,4786945⟩,
  ⟨4560474,4786480⟩,
  ⟨4559989,4786016⟩,
  ⟨4559505,4785553⟩,
  ⟨4559021,4785090⟩,
  ⟨4558538,4784627⟩,
  ⟨4558056,4784165⟩,
  ⟨4557573,4783703⟩,
  ⟨4557092,4783242⟩,
  ⟨4556611,4782782⟩,
  ⟨4556130,4782322⟩,
  ⟨4555650,4781862⟩,
  ⟨4555170,4781403⟩,
  ⟨4554691,4780944⟩,
  ⟨4554213,4780486⟩,
  ⟨4553735,4780028⟩,
  ⟨4553257,4779571⟩,
  ⟨4552780,4779115⟩,
  ⟨4552303,4778658⟩,
  ⟨4551827,4778202⟩,
  ⟨4551351,4777747⟩,
  ⟨4550876,4777292⟩,
  ⟨4550402,4776838⟩,
  ⟨4549927,4776384⟩,
  ⟨4549454,4775931⟩,
  ⟨4548981,4775478⟩,
  ⟨4548508,4775025⟩,
  ⟨4548036,4774573⟩,
  ⟨4547564,4774122⟩,
  ⟨4547093,4773671⟩,
  ⟨4546622,4773220⟩,
  ⟨4546152,4772770⟩
]

theorem screenA156000Block00864_00896 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00864 screenA156000Boundary00896 screenA156000Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 864 screenA156000Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows00896_00928 : List CellEndpoint := [
  ⟨4545682,4772320⟩,
  ⟨4545212,4771871⟩,
  ⟨4544744,4771422⟩,
  ⟨4544275,4770974⟩,
  ⟨4543807,4770526⟩,
  ⟨4543340,4770079⟩,
  ⟨4542873,4769632⟩,
  ⟨4542406,4769186⟩,
  ⟨4541940,4768740⟩,
  ⟨4541475,4768294⟩,
  ⟨4541010,4767849⟩,
  ⟨4540545,4767404⟩,
  ⟨4540081,4766960⟩,
  ⟨4539617,4766516⟩,
  ⟨4539154,4766073⟩,
  ⟨4538691,4765630⟩,
  ⟨4538229,4765188⟩,
  ⟨4537767,4764746⟩,
  ⟨4537306,4764305⟩,
  ⟨4536845,4763863⟩,
  ⟨4536385,4763423⟩,
  ⟨4535925,4762983⟩,
  ⟨4535465,4762543⟩,
  ⟨4535006,4762104⟩,
  ⟨4534548,4761665⟩,
  ⟨4534089,4761226⟩,
  ⟨4533632,4760789⟩,
  ⟨4533174,4760351⟩,
  ⟨4532718,4759914⟩,
  ⟨4532261,4759477⟩,
  ⟨4531805,4759041⟩,
  ⟨4531350,4758605⟩
]

theorem screenA156000Block00896_00928 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00896 screenA156000Boundary00928 screenA156000Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 896 screenA156000Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows00928_00960 : List CellEndpoint := [
  ⟨4530895,4758170⟩,
  ⟨4530441,4757735⟩,
  ⟨4529986,4757301⟩,
  ⟨4529533,4756866⟩,
  ⟨4529080,4756433⟩,
  ⟨4528627,4756000⟩,
  ⟨4528175,4755567⟩,
  ⟨4527723,4755135⟩,
  ⟨4527271,4754703⟩,
  ⟨4526820,4754271⟩,
  ⟨4526370,4753840⟩,
  ⟨4525920,4753409⟩,
  ⟨4525470,4752979⟩,
  ⟨4525021,4752549⟩,
  ⟨4524572,4752120⟩,
  ⟨4524123,4751691⟩,
  ⟨4523676,4751262⟩,
  ⟨4523228,4750834⟩,
  ⟨4522781,4750407⟩,
  ⟨4522334,4749979⟩,
  ⟨4521888,4749552⟩,
  ⟨4521442,4749126⟩,
  ⟨4520997,4748700⟩,
  ⟨4520552,4748274⟩,
  ⟨4520108,4747849⟩,
  ⟨4519663,4747424⟩,
  ⟨4519220,4747000⟩,
  ⟨4518777,4746576⟩,
  ⟨4518334,4746152⟩,
  ⟨4517891,4745729⟩,
  ⟨4517449,4745306⟩,
  ⟨4517008,4744884⟩
]

theorem screenA156000Block00928_00960 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00928 screenA156000Boundary00960 screenA156000Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 928 screenA156000Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows00960_00992 : List CellEndpoint := [
  ⟨4516567,4744462⟩,
  ⟨4516126,4744041⟩,
  ⟨4515686,4743619⟩,
  ⟨4515246,4743199⟩,
  ⟨4514807,4742778⟩,
  ⟨4514368,4742358⟩,
  ⟨4513929,4741939⟩,
  ⟨4513491,4741520⟩,
  ⟨4513053,4741101⟩,
  ⟨4512616,4740683⟩,
  ⟨4512179,4740265⟩,
  ⟨4511742,4739847⟩,
  ⟨4511306,4739430⟩,
  ⟨4510870,4739013⟩,
  ⟨4510435,4738597⟩,
  ⟨4510000,4738181⟩,
  ⟨4509566,4737765⟩,
  ⟨4509131,4737350⟩,
  ⟨4508698,4736935⟩,
  ⟨4508264,4736521⟩,
  ⟨4507832,4736107⟩,
  ⟨4507399,4735693⟩,
  ⟨4506967,4735280⟩,
  ⟨4506535,4734867⟩,
  ⟨4506104,4734455⟩,
  ⟨4505673,4734043⟩,
  ⟨4505243,4733631⟩,
  ⟨4504813,4733220⟩,
  ⟨4504383,4732809⟩,
  ⟨4503954,4732398⟩,
  ⟨4503525,4731988⟩,
  ⟨4503096,4731578⟩
]

theorem screenA156000Block00960_00992 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00960 screenA156000Boundary00992 screenA156000Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 960 screenA156000Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows00992_01024 : List CellEndpoint := [
  ⟨4502668,4731169⟩,
  ⟨4502240,4730760⟩,
  ⟨4501813,4730351⟩,
  ⟨4501386,4729943⟩,
  ⟨4500960,4729535⟩,
  ⟨4500534,4729127⟩,
  ⟨4500108,4728720⟩,
  ⟨4499682,4728314⟩,
  ⟨4499257,4727907⟩,
  ⟨4498833,4727501⟩,
  ⟨4498409,4727096⟩,
  ⟨4497985,4726690⟩,
  ⟨4497561,4726285⟩,
  ⟨4497138,4725881⟩,
  ⟨4496716,4725477⟩,
  ⟨4496293,4725073⟩,
  ⟨4495872,4724669⟩,
  ⟨4495450,4724266⟩,
  ⟨4495029,4723864⟩,
  ⟨4494608,4723461⟩,
  ⟨4494188,4723060⟩,
  ⟨4493768,4722658⟩,
  ⟨4493348,4722257⟩,
  ⟨4492929,4721856⟩,
  ⟨4492510,4721455⟩,
  ⟨4492092,4721055⟩,
  ⟨4491673,4720655⟩,
  ⟨4491256,4720256⟩,
  ⟨4490838,4719857⟩,
  ⟨4490421,4719458⟩,
  ⟨4490005,4719060⟩,
  ⟨4489588,4718662⟩
]

theorem screenA156000Block00992_01024 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00992 screenA156000Boundary01024 screenA156000Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 992 screenA156000Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows00512_00576 : List CellEndpoint := screenA156000Rows00512_00544++screenA156000Rows00544_00576
theorem screenA156000Block00512_00576 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00512 screenA156000Boundary00576 screenA156000Rows00512_00576 :=
  screenA156000Block00512_00544.append screenA156000Block00544_00576

def screenA156000Rows00576_00640 : List CellEndpoint := screenA156000Rows00576_00608++screenA156000Rows00608_00640
theorem screenA156000Block00576_00640 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00576 screenA156000Boundary00640 screenA156000Rows00576_00640 :=
  screenA156000Block00576_00608.append screenA156000Block00608_00640

def screenA156000Rows00512_00640 : List CellEndpoint := screenA156000Rows00512_00576++screenA156000Rows00576_00640
theorem screenA156000Block00512_00640 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00512 screenA156000Boundary00640 screenA156000Rows00512_00640 :=
  screenA156000Block00512_00576.append screenA156000Block00576_00640

def screenA156000Rows00640_00704 : List CellEndpoint := screenA156000Rows00640_00672++screenA156000Rows00672_00704
theorem screenA156000Block00640_00704 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00640 screenA156000Boundary00704 screenA156000Rows00640_00704 :=
  screenA156000Block00640_00672.append screenA156000Block00672_00704

def screenA156000Rows00704_00768 : List CellEndpoint := screenA156000Rows00704_00736++screenA156000Rows00736_00768
theorem screenA156000Block00704_00768 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00704 screenA156000Boundary00768 screenA156000Rows00704_00768 :=
  screenA156000Block00704_00736.append screenA156000Block00736_00768

def screenA156000Rows00640_00768 : List CellEndpoint := screenA156000Rows00640_00704++screenA156000Rows00704_00768
theorem screenA156000Block00640_00768 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00640 screenA156000Boundary00768 screenA156000Rows00640_00768 :=
  screenA156000Block00640_00704.append screenA156000Block00704_00768

def screenA156000Rows00512_00768 : List CellEndpoint := screenA156000Rows00512_00640++screenA156000Rows00640_00768
theorem screenA156000Block00512_00768 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00512 screenA156000Boundary00768 screenA156000Rows00512_00768 :=
  screenA156000Block00512_00640.append screenA156000Block00640_00768

def screenA156000Rows00768_00832 : List CellEndpoint := screenA156000Rows00768_00800++screenA156000Rows00800_00832
theorem screenA156000Block00768_00832 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00768 screenA156000Boundary00832 screenA156000Rows00768_00832 :=
  screenA156000Block00768_00800.append screenA156000Block00800_00832

def screenA156000Rows00832_00896 : List CellEndpoint := screenA156000Rows00832_00864++screenA156000Rows00864_00896
theorem screenA156000Block00832_00896 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00832 screenA156000Boundary00896 screenA156000Rows00832_00896 :=
  screenA156000Block00832_00864.append screenA156000Block00864_00896

def screenA156000Rows00768_00896 : List CellEndpoint := screenA156000Rows00768_00832++screenA156000Rows00832_00896
theorem screenA156000Block00768_00896 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00768 screenA156000Boundary00896 screenA156000Rows00768_00896 :=
  screenA156000Block00768_00832.append screenA156000Block00832_00896

def screenA156000Rows00896_00960 : List CellEndpoint := screenA156000Rows00896_00928++screenA156000Rows00928_00960
theorem screenA156000Block00896_00960 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00896 screenA156000Boundary00960 screenA156000Rows00896_00960 :=
  screenA156000Block00896_00928.append screenA156000Block00928_00960

def screenA156000Rows00960_01024 : List CellEndpoint := screenA156000Rows00960_00992++screenA156000Rows00992_01024
theorem screenA156000Block00960_01024 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00960 screenA156000Boundary01024 screenA156000Rows00960_01024 :=
  screenA156000Block00960_00992.append screenA156000Block00992_01024

def screenA156000Rows00896_01024 : List CellEndpoint := screenA156000Rows00896_00960++screenA156000Rows00960_01024
theorem screenA156000Block00896_01024 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00896 screenA156000Boundary01024 screenA156000Rows00896_01024 :=
  screenA156000Block00896_00960.append screenA156000Block00960_01024

def screenA156000Rows00768_01024 : List CellEndpoint := screenA156000Rows00768_00896++screenA156000Rows00896_01024
theorem screenA156000Block00768_01024 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00768 screenA156000Boundary01024 screenA156000Rows00768_01024 :=
  screenA156000Block00768_00896.append screenA156000Block00896_01024

def screenA156000Rows00512_01024 : List CellEndpoint := screenA156000Rows00512_00768++screenA156000Rows00768_01024
theorem screenA156000Block00512_01024 : GridCertificateBlock screenA156000Parameters screenA156000Boundary00512 screenA156000Boundary01024 screenA156000Rows00512_01024 :=
  screenA156000Block00512_00768.append screenA156000Block00768_01024

end V8.RealModel.ScreenGrid
