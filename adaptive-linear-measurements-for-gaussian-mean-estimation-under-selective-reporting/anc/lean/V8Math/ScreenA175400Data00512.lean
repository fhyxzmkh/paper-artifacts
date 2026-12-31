import V8Math.ScreenA175400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA175400Rows00512_00544 : List CellEndpoint := [
  ⟨4799514,5015813⟩,
  ⟨4798733,5015063⟩,
  ⟨4797955,5014314⟩,
  ⟨4797177,5013567⟩,
  ⟨4796401,5012820⟩,
  ⟨4795627,5012076⟩,
  ⟨4794854,5011332⟩,
  ⟨4794082,5010590⟩,
  ⟨4793311,5009849⟩,
  ⟨4792542,5009109⟩,
  ⟨4791774,5008371⟩,
  ⟨4791008,5007634⟩,
  ⟨4790243,5006899⟩,
  ⟨4789479,5006164⟩,
  ⟨4788717,5005431⟩,
  ⟨4787956,5004700⟩,
  ⟨4787196,5003969⟩,
  ⟨4786438,5003240⟩,
  ⟨4785681,5002512⟩,
  ⟨4784925,5001785⟩,
  ⟨4784171,5001060⟩,
  ⟨4783417,5000336⟩,
  ⟨4782666,4999613⟩,
  ⟨4781915,4998892⟩,
  ⟨4781166,4998171⟩,
  ⟨4780418,4997452⟩,
  ⟨4779671,4996735⟩,
  ⟨4778926,4996018⟩,
  ⟨4778182,4995303⟩,
  ⟨4777439,4994589⟩,
  ⟨4776697,4993876⟩,
  ⟨4775957,4993164⟩
]

theorem screenA175400Block00512_00544 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00512 screenA175400Boundary00544 screenA175400Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 512 screenA175400Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows00544_00576 : List CellEndpoint := [
  ⟨4775218,4992453⟩,
  ⟨4774480,4991744⟩,
  ⟨4773743,4991036⟩,
  ⟨4773008,4990329⟩,
  ⟨4772274,4989624⟩,
  ⟨4771541,4988919⟩,
  ⟨4770809,4988216⟩,
  ⟨4770079,4987514⟩,
  ⟨4769349,4986813⟩,
  ⟨4768621,4986113⟩,
  ⟨4767895,4985415⟩,
  ⟨4767169,4984717⟩,
  ⟨4766445,4984021⟩,
  ⟨4765721,4983326⟩,
  ⟨4764999,4982632⟩,
  ⟨4764279,4981940⟩,
  ⟨4763559,4981248⟩,
  ⟨4762841,4980557⟩,
  ⟨4762123,4979868⟩,
  ⟨4761407,4979180⟩,
  ⟨4760692,4978493⟩,
  ⟨4759979,4977807⟩,
  ⟨4759266,4977122⟩,
  ⟨4758554,4976439⟩,
  ⟨4757844,4975756⟩,
  ⟨4757135,4975075⟩,
  ⟨4756427,4974394⟩,
  ⟨4755720,4973715⟩,
  ⟨4755014,4973037⟩,
  ⟨4754310,4972360⟩,
  ⟨4753606,4971684⟩,
  ⟨4752904,4971009⟩
]

theorem screenA175400Block00544_00576 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00544 screenA175400Boundary00576 screenA175400Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 544 screenA175400Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows00576_00608 : List CellEndpoint := [
  ⟨4752203,4970336⟩,
  ⟨4751503,4969663⟩,
  ⟨4750804,4968991⟩,
  ⟨4750106,4968321⟩,
  ⟨4749409,4967651⟩,
  ⟨4748714,4966983⟩,
  ⟨4748019,4966316⟩,
  ⟨4747326,4965649⟩,
  ⟨4746633,4964984⟩,
  ⟨4745942,4964320⟩,
  ⟨4745252,4963657⟩,
  ⟨4744563,4962995⟩,
  ⟨4743875,4962334⟩,
  ⟨4743188,4961674⟩,
  ⟨4742502,4961015⟩,
  ⟨4741817,4960357⟩,
  ⟨4741133,4959701⟩,
  ⟨4740451,4959045⟩,
  ⟨4739769,4958390⟩,
  ⟨4739088,4957736⟩,
  ⟨4738409,4957084⟩,
  ⟨4737730,4956432⟩,
  ⟨4737053,4955781⟩,
  ⟨4736377,4955131⟩,
  ⟨4735701,4954483⟩,
  ⟨4735027,4953835⟩,
  ⟨4734354,4953188⟩,
  ⟨4733681,4952543⟩,
  ⟨4733010,4951898⟩,
  ⟨4732340,4951254⟩,
  ⟨4731671,4950612⟩,
  ⟨4731002,4949970⟩
]

theorem screenA175400Block00576_00608 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00576 screenA175400Boundary00608 screenA175400Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 576 screenA175400Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows00608_00640 : List CellEndpoint := [
  ⟨4730335,4949329⟩,
  ⟨4729669,4948689⟩,
  ⟨4729004,4948050⟩,
  ⟨4728340,4947413⟩,
  ⟨4727677,4946776⟩,
  ⟨4727014,4946140⟩,
  ⟨4726353,4945505⟩,
  ⟨4725693,4944871⟩,
  ⟨4725034,4944238⟩,
  ⟨4724376,4943606⟩,
  ⟨4723718,4942974⟩,
  ⟨4723062,4942344⟩,
  ⟨4722407,4941715⟩,
  ⟨4721753,4941087⟩,
  ⟨4721099,4940459⟩,
  ⟨4720447,4939833⟩,
  ⟨4719795,4939207⟩,
  ⟨4719145,4938583⟩,
  ⟨4718495,4937959⟩,
  ⟨4717847,4937336⟩,
  ⟨4717199,4936714⟩,
  ⟨4716553,4936093⟩,
  ⟨4715907,4935473⟩,
  ⟨4715262,4934854⟩,
  ⟨4714618,4934236⟩,
  ⟨4713975,4933619⟩,
  ⟨4713333,4933003⟩,
  ⟨4712692,4932387⟩,
  ⟨4712052,4931773⟩,
  ⟨4711413,4931159⟩,
  ⟨4710775,4930546⟩,
  ⟨4710137,4929934⟩
]

theorem screenA175400Block00608_00640 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00608 screenA175400Boundary00640 screenA175400Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 608 screenA175400Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows00640_00672 : List CellEndpoint := [
  ⟨4709501,4929323⟩,
  ⟨4708865,4928713⟩,
  ⟨4708231,4928104⟩,
  ⟨4707597,4927495⟩,
  ⟨4706964,4926888⟩,
  ⟨4706332,4926281⟩,
  ⟨4705701,4925676⟩,
  ⟨4705071,4925071⟩,
  ⟨4704442,4924467⟩,
  ⟨4703814,4923863⟩,
  ⟨4703186,4923261⟩,
  ⟨4702560,4922660⟩,
  ⟨4701934,4922059⟩,
  ⟨4701309,4921459⟩,
  ⟨4700685,4920861⟩,
  ⟨4700062,4920263⟩,
  ⟨4699440,4919665⟩,
  ⟨4698819,4919069⟩,
  ⟨4698198,4918473⟩,
  ⟨4697579,4917879⟩,
  ⟨4696960,4917285⟩,
  ⟨4696342,4916692⟩,
  ⟨4695725,4916100⟩,
  ⟨4695109,4915508⟩,
  ⟨4694494,4914918⟩,
  ⟨4693880,4914328⟩,
  ⟨4693266,4913739⟩,
  ⟨4692653,4913151⟩,
  ⟨4692041,4912564⟩,
  ⟨4691430,4911978⟩,
  ⟨4690820,4911392⟩,
  ⟨4690211,4910807⟩
]

theorem screenA175400Block00640_00672 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00640 screenA175400Boundary00672 screenA175400Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 640 screenA175400Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows00672_00704 : List CellEndpoint := [
  ⟨4689602,4910223⟩,
  ⟨4688995,4909640⟩,
  ⟨4688388,4909058⟩,
  ⟨4687782,4908476⟩,
  ⟨4687176,4907895⟩,
  ⟨4686572,4907315⟩,
  ⟨4685968,4906736⟩,
  ⟨4685366,4906158⟩,
  ⟨4684764,4905580⟩,
  ⟨4684163,4905003⟩,
  ⟨4683562,4904427⟩,
  ⟨4682963,4903852⟩,
  ⟨4682364,4903277⟩,
  ⟨4681766,4902704⟩,
  ⟨4681169,4902131⟩,
  ⟨4680573,4901558⟩,
  ⟨4679977,4900987⟩,
  ⟨4679382,4900416⟩,
  ⟨4678788,4899846⟩,
  ⟨4678195,4899277⟩,
  ⟨4677603,4898709⟩,
  ⟨4677011,4898141⟩,
  ⟨4676420,4897575⟩,
  ⟨4675830,4897008⟩,
  ⟨4675241,4896443⟩,
  ⟨4674653,4895879⟩,
  ⟨4674065,4895315⟩,
  ⟨4673478,4894752⟩,
  ⟨4672892,4894189⟩,
  ⟨4672307,4893628⟩,
  ⟨4671722,4893067⟩,
  ⟨4671138,4892507⟩
]

theorem screenA175400Block00672_00704 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00672 screenA175400Boundary00704 screenA175400Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 672 screenA175400Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows00704_00736 : List CellEndpoint := [
  ⟨4670555,4891947⟩,
  ⟨4669973,4891389⟩,
  ⟨4669391,4890831⟩,
  ⟨4668810,4890274⟩,
  ⟨4668230,4889717⟩,
  ⟨4667651,4889161⟩,
  ⟨4667072,4888606⟩,
  ⟨4666495,4888052⟩,
  ⟨4665918,4887499⟩,
  ⟨4665341,4886946⟩,
  ⟨4664766,4886394⟩,
  ⟨4664191,4885842⟩,
  ⟨4663617,4885292⟩,
  ⟨4663043,4884742⟩,
  ⟨4662471,4884192⟩,
  ⟨4661899,4883644⟩,
  ⟨4661328,4883096⟩,
  ⟨4660757,4882549⟩,
  ⟨4660187,4882002⟩,
  ⟨4659618,4881457⟩,
  ⟨4659050,4880911⟩,
  ⟨4658483,4880367⟩,
  ⟨4657916,4879823⟩,
  ⟨4657350,4879280⟩,
  ⟨4656784,4878738⟩,
  ⟨4656219,4878197⟩,
  ⟨4655655,4877656⟩,
  ⟨4655092,4877115⟩,
  ⟨4654530,4876576⟩,
  ⟨4653968,4876037⟩,
  ⟨4653407,4875499⟩,
  ⟨4652846,4874961⟩
]

theorem screenA175400Block00704_00736 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00704 screenA175400Boundary00736 screenA175400Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 704 screenA175400Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows00736_00768 : List CellEndpoint := [
  ⟨4652286,4874425⟩,
  ⟨4651727,4873888⟩,
  ⟨4651169,4873353⟩,
  ⟨4650611,4872818⟩,
  ⟨4650054,4872284⟩,
  ⟨4649498,4871750⟩,
  ⟨4648942,4871218⟩,
  ⟨4648387,4870686⟩,
  ⟨4647833,4870154⟩,
  ⟨4647279,4869623⟩,
  ⟨4646727,4869093⟩,
  ⟨4646174,4868564⟩,
  ⟨4645623,4868035⟩,
  ⟨4645072,4867506⟩,
  ⟨4644522,4866979⟩,
  ⟨4643972,4866452⟩,
  ⟨4643423,4865926⟩,
  ⟨4642875,4865400⟩,
  ⟨4642328,4864875⟩,
  ⟨4641781,4864351⟩,
  ⟨4641235,4863827⟩,
  ⟨4640689,4863304⟩,
  ⟨4640144,4862782⟩,
  ⟨4639600,4862260⟩,
  ⟨4639057,4861739⟩,
  ⟨4638514,4861218⟩,
  ⟨4637971,4860699⟩,
  ⟨4637430,4860179⟩,
  ⟨4636889,4859661⟩,
  ⟨4636349,4859143⟩,
  ⟨4635809,4858625⟩,
  ⟨4635270,4858109⟩
]

theorem screenA175400Block00736_00768 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00736 screenA175400Boundary00768 screenA175400Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 736 screenA175400Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows00768_00800 : List CellEndpoint := [
  ⟨4634732,4857593⟩,
  ⟨4634194,4857077⟩,
  ⟨4633657,4856562⟩,
  ⟨4633121,4856048⟩,
  ⟨4632585,4855534⟩,
  ⟨4632050,4855021⟩,
  ⟨4631515,4854509⟩,
  ⟨4630981,4853997⟩,
  ⟨4630448,4853486⟩,
  ⟨4629915,4852975⟩,
  ⟨4629383,4852465⟩,
  ⟨4628852,4851956⟩,
  ⟨4628321,4851447⟩,
  ⟨4627791,4850939⟩,
  ⟨4627262,4850432⟩,
  ⟨4626733,4849925⟩,
  ⟨4626204,4849418⟩,
  ⟨4625677,4848913⟩,
  ⟨4625150,4848407⟩,
  ⟨4624623,4847903⟩,
  ⟨4624098,4847399⟩,
  ⟨4623572,4846895⟩,
  ⟨4623048,4846393⟩,
  ⟨4622524,4845890⟩,
  ⟨4622000,4845389⟩,
  ⟨4621478,4844888⟩,
  ⟨4620955,4844387⟩,
  ⟨4620434,4843887⟩,
  ⟨4619913,4843388⟩,
  ⟨4619393,4842889⟩,
  ⟨4618873,4842391⟩,
  ⟨4618354,4841894⟩
]

theorem screenA175400Block00768_00800 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00768 screenA175400Boundary00800 screenA175400Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 768 screenA175400Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows00800_00832 : List CellEndpoint := [
  ⟨4617835,4841397⟩,
  ⟨4617317,4840900⟩,
  ⟨4616800,4840404⟩,
  ⟨4616283,4839909⟩,
  ⟨4615767,4839414⟩,
  ⟨4615251,4838920⟩,
  ⟨4614736,4838427⟩,
  ⟨4614222,4837934⟩,
  ⟨4613708,4837441⟩,
  ⟨4613194,4836949⟩,
  ⟨4612682,4836458⟩,
  ⟨4612170,4835967⟩,
  ⟨4611658,4835477⟩,
  ⟨4611147,4834988⟩,
  ⟨4610637,4834498⟩,
  ⟨4610127,4834010⟩,
  ⟨4609618,4833522⟩,
  ⟨4609109,4833035⟩,
  ⟨4608601,4832548⟩,
  ⟨4608093,4832061⟩,
  ⟨4607586,4831576⟩,
  ⟨4607080,4831090⟩,
  ⟨4606574,4830606⟩,
  ⟨4606069,4830122⟩,
  ⟨4605564,4829638⟩,
  ⟨4605060,4829155⟩,
  ⟨4604556,4828672⟩,
  ⟨4604053,4828190⟩,
  ⟨4603551,4827709⟩,
  ⟨4603049,4827228⟩,
  ⟨4602548,4826748⟩,
  ⟨4602047,4826268⟩
]

theorem screenA175400Block00800_00832 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00800 screenA175400Boundary00832 screenA175400Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 800 screenA175400Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows00832_00864 : List CellEndpoint := [
  ⟨4601546,4825789⟩,
  ⟨4601047,4825310⟩,
  ⟨4600548,4824832⟩,
  ⟨4600049,4824354⟩,
  ⟨4599551,4823877⟩,
  ⟨4599053,4823400⟩,
  ⟨4598556,4822924⟩,
  ⟨4598060,4822448⟩,
  ⟨4597564,4821973⟩,
  ⟨4597069,4821499⟩,
  ⟨4596574,4821025⟩,
  ⟨4596080,4820551⟩,
  ⟨4595586,4820078⟩,
  ⟨4595093,4819606⟩,
  ⟨4594600,4819134⟩,
  ⟨4594108,4818662⟩,
  ⟨4593616,4818191⟩,
  ⟨4593125,4817721⟩,
  ⟨4592635,4817251⟩,
  ⟨4592145,4816782⟩,
  ⟨4591655,4816313⟩,
  ⟨4591166,4815844⟩,
  ⟨4590678,4815376⟩,
  ⟨4590190,4814909⟩,
  ⟨4589702,4814442⟩,
  ⟨4589215,4813976⟩,
  ⟨4588729,4813510⟩,
  ⟨4588243,4813045⟩,
  ⟨4587758,4812580⟩,
  ⟨4587273,4812115⟩,
  ⟨4586789,4811652⟩,
  ⟨4586305,4811188⟩
]

theorem screenA175400Block00832_00864 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00832 screenA175400Boundary00864 screenA175400Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 832 screenA175400Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows00864_00896 : List CellEndpoint := [
  ⟨4585822,4810725⟩,
  ⟨4585339,4810263⟩,
  ⟨4584857,4809801⟩,
  ⟨4584375,4809340⟩,
  ⟨4583894,4808879⟩,
  ⟨4583413,4808418⟩,
  ⟨4582933,4807958⟩,
  ⟨4582453,4807499⟩,
  ⟨4581974,4807040⟩,
  ⟨4581495,4806582⟩,
  ⟨4581017,4806124⟩,
  ⟨4580539,4805666⟩,
  ⟨4580062,4805209⟩,
  ⟨4579585,4804752⟩,
  ⟨4579109,4804296⟩,
  ⟨4578633,4803841⟩,
  ⟨4578158,4803386⟩,
  ⟨4577683,4802931⟩,
  ⟨4577209,4802477⟩,
  ⟨4576735,4802023⟩,
  ⟨4576262,4801570⟩,
  ⟨4575789,4801117⟩,
  ⟨4575317,4800665⟩,
  ⟨4574845,4800213⟩,
  ⟨4574374,4799762⟩,
  ⟨4573903,4799311⟩,
  ⟨4573433,4798861⟩,
  ⟨4572963,4798411⟩,
  ⟨4572494,4797961⟩,
  ⟨4572025,4797512⟩,
  ⟨4571556,4797064⟩,
  ⟨4571088,4796616⟩
]

theorem screenA175400Block00864_00896 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00864 screenA175400Boundary00896 screenA175400Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 864 screenA175400Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows00896_00928 : List CellEndpoint := [
  ⟨4570621,4796168⟩,
  ⟨4570154,4795721⟩,
  ⟨4569687,4795274⟩,
  ⟨4569221,4794828⟩,
  ⟨4568756,4794383⟩,
  ⟨4568291,4793937⟩,
  ⟨4567826,4793492⟩,
  ⟨4567362,4793048⟩,
  ⟨4566898,4792604⟩,
  ⟨4566435,4792161⟩,
  ⟨4565972,4791718⟩,
  ⟨4565510,4791275⟩,
  ⟨4565048,4790833⟩,
  ⟨4564587,4790391⟩,
  ⟨4564126,4789950⟩,
  ⟨4563666,4789509⟩,
  ⟨4563206,4789069⟩,
  ⟨4562746,4788629⟩,
  ⟨4562287,4788189⟩,
  ⟨4561829,4787750⟩,
  ⟨4561371,4787312⟩,
  ⟨4560913,4786874⟩,
  ⟨4560456,4786436⟩,
  ⟨4559999,4785999⟩,
  ⟨4559543,4785562⟩,
  ⟨4559087,4785126⟩,
  ⟨4558632,4784690⟩,
  ⟨4558177,4784254⟩,
  ⟨4557722,4783819⟩,
  ⟨4557268,4783385⟩,
  ⟨4556815,4782950⟩,
  ⟨4556361,4782517⟩
]

theorem screenA175400Block00896_00928 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00896 screenA175400Boundary00928 screenA175400Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 896 screenA175400Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows00928_00960 : List CellEndpoint := [
  ⟨4555909,4782083⟩,
  ⟨4555457,4781650⟩,
  ⟨4555005,4781218⟩,
  ⟨4554553,4780786⟩,
  ⟨4554102,4780354⟩,
  ⟨4553652,4779923⟩,
  ⟨4553202,4779492⟩,
  ⟨4552752,4779062⟩,
  ⟨4552303,4778632⟩,
  ⟨4551855,4778203⟩,
  ⟨4551406,4777773⟩,
  ⟨4550958,4777345⟩,
  ⟨4550511,4776917⟩,
  ⟨4550064,4776489⟩,
  ⟨4549618,4776061⟩,
  ⟨4549171,4775634⟩,
  ⟨4548726,4775208⟩,
  ⟨4548281,4774782⟩,
  ⟨4547836,4774356⟩,
  ⟨4547391,4773931⟩,
  ⟨4546947,4773506⟩,
  ⟨4546504,4773081⟩,
  ⟨4546061,4772657⟩,
  ⟨4545618,4772234⟩,
  ⟨4545176,4771810⟩,
  ⟨4544734,4771388⟩,
  ⟨4544293,4770965⟩,
  ⟨4543852,4770543⟩,
  ⟨4543411,4770121⟩,
  ⟨4542971,4769700⟩,
  ⟨4542531,4769279⟩,
  ⟨4542092,4768859⟩
]

theorem screenA175400Block00928_00960 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00928 screenA175400Boundary00960 screenA175400Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 928 screenA175400Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows00960_00992 : List CellEndpoint := [
  ⟨4541653,4768439⟩,
  ⟨4541215,4768020⟩,
  ⟨4540777,4767600⟩,
  ⟨4540339,4767182⟩,
  ⟨4539902,4766763⟩,
  ⟨4539465,4766345⟩,
  ⟨4539029,4765928⟩,
  ⟨4538593,4765510⟩,
  ⟨4538157,4765094⟩,
  ⟨4537722,4764677⟩,
  ⟨4537287,4764261⟩,
  ⟨4536853,4763846⟩,
  ⟨4536419,4763430⟩,
  ⟨4535986,4763016⟩,
  ⟨4535552,4762601⟩,
  ⟨4535120,4762187⟩,
  ⟨4534688,4761774⟩,
  ⟨4534256,4761360⟩,
  ⟨4533824,4760947⟩,
  ⟨4533393,4760535⟩,
  ⟨4532962,4760123⟩,
  ⟨4532532,4759711⟩,
  ⟨4532102,4759300⟩,
  ⟨4531673,4758889⟩,
  ⟨4531244,4758478⟩,
  ⟨4530815,4758068⟩,
  ⟨4530387,4757658⟩,
  ⟨4529959,4757249⟩,
  ⟨4529531,4756840⟩,
  ⟨4529104,4756431⟩,
  ⟨4528678,4756023⟩,
  ⟨4528251,4755615⟩
]

theorem screenA175400Block00960_00992 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00960 screenA175400Boundary00992 screenA175400Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 960 screenA175400Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows00992_01024 : List CellEndpoint := [
  ⟨4527825,4755208⟩,
  ⟨4527400,4754801⟩,
  ⟨4526975,4754394⟩,
  ⟨4526550,4753988⟩,
  ⟨4526126,4753582⟩,
  ⟨4525702,4753176⟩,
  ⟨4525278,4752771⟩,
  ⟨4524855,4752366⟩,
  ⟨4524432,4751962⟩,
  ⟨4524010,4751557⟩,
  ⟨4523588,4751154⟩,
  ⟨4523166,4750750⟩,
  ⟨4522745,4750347⟩,
  ⟨4522324,4749945⟩,
  ⟨4521903,4749543⟩,
  ⟨4521483,4749141⟩,
  ⟨4521064,4748739⟩,
  ⟨4520644,4748338⟩,
  ⟨4520225,4747937⟩,
  ⟨4519807,4747537⟩,
  ⟨4519388,4747137⟩,
  ⟨4518971,4746737⟩,
  ⟨4518553,4746338⟩,
  ⟨4518136,4745939⟩,
  ⟨4517719,4745540⟩,
  ⟨4517303,4745142⟩,
  ⟨4516887,4744744⟩,
  ⟨4516471,4744346⟩,
  ⟨4516056,4743949⟩,
  ⟨4515641,4743552⟩,
  ⟨4515227,4743156⟩,
  ⟨4514813,4742760⟩
]

theorem screenA175400Block00992_01024 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00992 screenA175400Boundary01024 screenA175400Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 992 screenA175400Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows00512_00576 : List CellEndpoint := screenA175400Rows00512_00544++screenA175400Rows00544_00576
theorem screenA175400Block00512_00576 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00512 screenA175400Boundary00576 screenA175400Rows00512_00576 :=
  screenA175400Block00512_00544.append screenA175400Block00544_00576

def screenA175400Rows00576_00640 : List CellEndpoint := screenA175400Rows00576_00608++screenA175400Rows00608_00640
theorem screenA175400Block00576_00640 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00576 screenA175400Boundary00640 screenA175400Rows00576_00640 :=
  screenA175400Block00576_00608.append screenA175400Block00608_00640

def screenA175400Rows00512_00640 : List CellEndpoint := screenA175400Rows00512_00576++screenA175400Rows00576_00640
theorem screenA175400Block00512_00640 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00512 screenA175400Boundary00640 screenA175400Rows00512_00640 :=
  screenA175400Block00512_00576.append screenA175400Block00576_00640

def screenA175400Rows00640_00704 : List CellEndpoint := screenA175400Rows00640_00672++screenA175400Rows00672_00704
theorem screenA175400Block00640_00704 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00640 screenA175400Boundary00704 screenA175400Rows00640_00704 :=
  screenA175400Block00640_00672.append screenA175400Block00672_00704

def screenA175400Rows00704_00768 : List CellEndpoint := screenA175400Rows00704_00736++screenA175400Rows00736_00768
theorem screenA175400Block00704_00768 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00704 screenA175400Boundary00768 screenA175400Rows00704_00768 :=
  screenA175400Block00704_00736.append screenA175400Block00736_00768

def screenA175400Rows00640_00768 : List CellEndpoint := screenA175400Rows00640_00704++screenA175400Rows00704_00768
theorem screenA175400Block00640_00768 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00640 screenA175400Boundary00768 screenA175400Rows00640_00768 :=
  screenA175400Block00640_00704.append screenA175400Block00704_00768

def screenA175400Rows00512_00768 : List CellEndpoint := screenA175400Rows00512_00640++screenA175400Rows00640_00768
theorem screenA175400Block00512_00768 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00512 screenA175400Boundary00768 screenA175400Rows00512_00768 :=
  screenA175400Block00512_00640.append screenA175400Block00640_00768

def screenA175400Rows00768_00832 : List CellEndpoint := screenA175400Rows00768_00800++screenA175400Rows00800_00832
theorem screenA175400Block00768_00832 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00768 screenA175400Boundary00832 screenA175400Rows00768_00832 :=
  screenA175400Block00768_00800.append screenA175400Block00800_00832

def screenA175400Rows00832_00896 : List CellEndpoint := screenA175400Rows00832_00864++screenA175400Rows00864_00896
theorem screenA175400Block00832_00896 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00832 screenA175400Boundary00896 screenA175400Rows00832_00896 :=
  screenA175400Block00832_00864.append screenA175400Block00864_00896

def screenA175400Rows00768_00896 : List CellEndpoint := screenA175400Rows00768_00832++screenA175400Rows00832_00896
theorem screenA175400Block00768_00896 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00768 screenA175400Boundary00896 screenA175400Rows00768_00896 :=
  screenA175400Block00768_00832.append screenA175400Block00832_00896

def screenA175400Rows00896_00960 : List CellEndpoint := screenA175400Rows00896_00928++screenA175400Rows00928_00960
theorem screenA175400Block00896_00960 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00896 screenA175400Boundary00960 screenA175400Rows00896_00960 :=
  screenA175400Block00896_00928.append screenA175400Block00928_00960

def screenA175400Rows00960_01024 : List CellEndpoint := screenA175400Rows00960_00992++screenA175400Rows00992_01024
theorem screenA175400Block00960_01024 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00960 screenA175400Boundary01024 screenA175400Rows00960_01024 :=
  screenA175400Block00960_00992.append screenA175400Block00992_01024

def screenA175400Rows00896_01024 : List CellEndpoint := screenA175400Rows00896_00960++screenA175400Rows00960_01024
theorem screenA175400Block00896_01024 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00896 screenA175400Boundary01024 screenA175400Rows00896_01024 :=
  screenA175400Block00896_00960.append screenA175400Block00960_01024

def screenA175400Rows00768_01024 : List CellEndpoint := screenA175400Rows00768_00896++screenA175400Rows00896_01024
theorem screenA175400Block00768_01024 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00768 screenA175400Boundary01024 screenA175400Rows00768_01024 :=
  screenA175400Block00768_00896.append screenA175400Block00896_01024

def screenA175400Rows00512_01024 : List CellEndpoint := screenA175400Rows00512_00768++screenA175400Rows00768_01024
theorem screenA175400Block00512_01024 : GridCertificateBlock screenA175400Parameters screenA175400Boundary00512 screenA175400Boundary01024 screenA175400Rows00512_01024 :=
  screenA175400Block00512_00768.append screenA175400Block00768_01024

end V8.RealModel.ScreenGrid
