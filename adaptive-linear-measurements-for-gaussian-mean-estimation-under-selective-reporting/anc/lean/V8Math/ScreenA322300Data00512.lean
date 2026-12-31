import V8Math.ScreenA322300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA322300Rows00512_00544 : List CellEndpoint := [
  ⟨4926817,5138114⟩,
  ⟨4926056,5137381⟩,
  ⟨4925295,5136648⟩,
  ⟨4924537,5135918⟩,
  ⟨4923780,5135188⟩,
  ⟨4923024,5134460⟩,
  ⟨4922269,5133733⟩,
  ⟨4921516,5133007⟩,
  ⟨4920764,5132283⟩,
  ⟨4920013,5131560⟩,
  ⟨4919264,5130838⟩,
  ⟨4918516,5130117⟩,
  ⟨4917769,5129398⟩,
  ⟨4917024,5128680⟩,
  ⟨4916280,5127964⟩,
  ⟨4915538,5127248⟩,
  ⟨4914796,5126534⟩,
  ⟨4914056,5125821⟩,
  ⟨4913317,5125110⟩,
  ⟨4912580,5124399⟩,
  ⟨4911844,5123690⟩,
  ⟨4911109,5122982⟩,
  ⟨4910375,5122276⟩,
  ⟨4909643,5121570⟩,
  ⟨4908912,5120866⟩,
  ⟨4908182,5120163⟩,
  ⟨4907453,5119462⟩,
  ⟨4906726,5118761⟩,
  ⟨4906000,5118062⟩,
  ⟨4905275,5117364⟩,
  ⟨4904551,5116667⟩,
  ⟨4903829,5115971⟩
]

theorem screenA322300Block00512_00544 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00512 screenA322300Boundary00544 screenA322300Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 512 screenA322300Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows00544_00576 : List CellEndpoint := [
  ⟨4903107,5115276⟩,
  ⟨4902387,5114583⟩,
  ⟨4901669,5113891⟩,
  ⟨4900951,5113200⟩,
  ⟨4900235,5112510⟩,
  ⟨4899520,5111822⟩,
  ⟨4898806,5111134⟩,
  ⟨4898093,5110448⟩,
  ⟨4897382,5109763⟩,
  ⟨4896671,5109079⟩,
  ⟨4895962,5108396⟩,
  ⟨4895254,5107714⟩,
  ⟨4894548,5107034⟩,
  ⟨4893842,5106354⟩,
  ⟨4893137,5105676⟩,
  ⟨4892434,5104999⟩,
  ⟨4891732,5104323⟩,
  ⟨4891031,5103648⟩,
  ⟨4890331,5102974⟩,
  ⟨4889633,5102301⟩,
  ⟨4888935,5101630⟩,
  ⟨4888239,5100959⟩,
  ⟨4887544,5100290⟩,
  ⟨4886850,5099622⟩,
  ⟨4886157,5098955⟩,
  ⟨4885465,5098289⟩,
  ⟨4884774,5097624⟩,
  ⟨4884084,5096960⟩,
  ⟨4883396,5096297⟩,
  ⟨4882709,5095635⟩,
  ⟨4882022,5094975⟩,
  ⟨4881337,5094315⟩
]

theorem screenA322300Block00544_00576 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00544 screenA322300Boundary00576 screenA322300Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 544 screenA322300Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows00576_00608 : List CellEndpoint := [
  ⟨4880653,5093657⟩,
  ⟨4879970,5092999⟩,
  ⟨4879288,5092343⟩,
  ⟨4878607,5091688⟩,
  ⟨4877928,5091033⟩,
  ⟨4877249,5090380⟩,
  ⟨4876572,5089728⟩,
  ⟨4875895,5089077⟩,
  ⟨4875220,5088427⟩,
  ⟨4874545,5087778⟩,
  ⟨4873872,5087129⟩,
  ⟨4873200,5086482⟩,
  ⟨4872529,5085837⟩,
  ⟨4871859,5085192⟩,
  ⟨4871190,5084548⟩,
  ⟨4870522,5083905⟩,
  ⟨4869855,5083263⟩,
  ⟨4869189,5082622⟩,
  ⟨4868524,5081982⟩,
  ⟨4867860,5081343⟩,
  ⟨4867197,5080705⟩,
  ⟨4866535,5080068⟩,
  ⟨4865874,5079432⟩,
  ⟨4865215,5078797⟩,
  ⟨4864556,5078163⟩,
  ⟨4863898,5077530⟩,
  ⟨4863242,5076898⟩,
  ⟨4862586,5076267⟩,
  ⟨4861931,5075637⟩,
  ⟨4861277,5075008⟩,
  ⟨4860625,5074380⟩,
  ⟨4859973,5073753⟩
]

theorem screenA322300Block00576_00608 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00576 screenA322300Boundary00608 screenA322300Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 576 screenA322300Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows00608_00640 : List CellEndpoint := [
  ⟨4859322,5073127⟩,
  ⟨4858672,5072502⟩,
  ⟨4858024,5071877⟩,
  ⟨4857376,5071254⟩,
  ⟨4856729,5070632⟩,
  ⟨4856083,5070010⟩,
  ⟨4855438,5069390⟩,
  ⟨4854795,5068770⟩,
  ⟨4854152,5068152⟩,
  ⟨4853510,5067534⟩,
  ⟨4852869,5066917⟩,
  ⟨4852229,5066301⟩,
  ⟨4851589,5065687⟩,
  ⟨4850951,5065073⟩,
  ⟨4850314,5064460⟩,
  ⟨4849678,5063847⟩,
  ⟨4849043,5063236⟩,
  ⟨4848408,5062626⟩,
  ⟨4847775,5062016⟩,
  ⟨4847142,5061408⟩,
  ⟨4846511,5060800⟩,
  ⟨4845880,5060194⟩,
  ⟨4845250,5059588⟩,
  ⟨4844621,5058983⟩,
  ⟨4843994,5058379⟩,
  ⟨4843367,5057776⟩,
  ⟨4842741,5057174⟩,
  ⟨4842115,5056572⟩,
  ⟨4841491,5055972⟩,
  ⟨4840868,5055372⟩,
  ⟨4840245,5054773⟩,
  ⟨4839624,5054175⟩
]

theorem screenA322300Block00608_00640 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00608 screenA322300Boundary00640 screenA322300Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 608 screenA322300Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows00640_00672 : List CellEndpoint := [
  ⟨4839003,5053578⟩,
  ⟨4838383,5052982⟩,
  ⟨4837765,5052387⟩,
  ⟨4837147,5051793⟩,
  ⟨4836530,5051199⟩,
  ⟨4835913,5050606⟩,
  ⟨4835298,5050015⟩,
  ⟨4834684,5049424⟩,
  ⟨4834070,5048833⟩,
  ⟨4833457,5048244⟩,
  ⟨4832846,5047656⟩,
  ⟨4832235,5047068⟩,
  ⟨4831625,5046481⟩,
  ⟨4831015,5045895⟩,
  ⟨4830407,5045310⟩,
  ⟨4829799,5044726⟩,
  ⟨4829193,5044143⟩,
  ⟨4828587,5043560⟩,
  ⟨4827982,5042978⟩,
  ⟨4827378,5042397⟩,
  ⟨4826775,5041817⟩,
  ⟨4826172,5041238⟩,
  ⟨4825571,5040659⟩,
  ⟨4824970,5040081⟩,
  ⟨4824370,5039505⟩,
  ⟨4823771,5038928⟩,
  ⟨4823173,5038353⟩,
  ⟨4822575,5037779⟩,
  ⟨4821979,5037205⟩,
  ⟨4821383,5036632⟩,
  ⟨4820788,5036060⟩,
  ⟨4820194,5035489⟩
]

theorem screenA322300Block00640_00672 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00640 screenA322300Boundary00672 screenA322300Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 640 screenA322300Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows00672_00704 : List CellEndpoint := [
  ⟨4819601,5034918⟩,
  ⟨4819008,5034348⟩,
  ⟨4818416,5033780⟩,
  ⟨4817825,5033211⟩,
  ⟨4817235,5032644⟩,
  ⟨4816646,5032077⟩,
  ⟨4816058,5031512⟩,
  ⟨4815470,5030947⟩,
  ⟨4814883,5030382⟩,
  ⟨4814297,5029819⟩,
  ⟨4813712,5029256⟩,
  ⟨4813127,5028694⟩,
  ⟨4812544,5028133⟩,
  ⟨4811961,5027572⟩,
  ⟨4811378,5027013⟩,
  ⟨4810797,5026454⟩,
  ⟨4810217,5025896⟩,
  ⟨4809637,5025338⟩,
  ⟨4809058,5024782⟩,
  ⟨4808479,5024226⟩,
  ⟨4807902,5023670⟩,
  ⟨4807325,5023116⟩,
  ⟨4806749,5022562⟩,
  ⟨4806174,5022009⟩,
  ⟨4805600,5021457⟩,
  ⟨4805026,5020906⟩,
  ⟨4804453,5020355⟩,
  ⟨4803881,5019805⟩,
  ⟨4803310,5019256⟩,
  ⟨4802739,5018707⟩,
  ⟨4802169,5018159⟩,
  ⟨4801600,5017612⟩
]

theorem screenA322300Block00672_00704 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00672 screenA322300Boundary00704 screenA322300Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 672 screenA322300Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows00704_00736 : List CellEndpoint := [
  ⟨4801032,5017066⟩,
  ⟨4800464,5016520⟩,
  ⟨4799897,5015975⟩,
  ⟨4799331,5015431⟩,
  ⟨4798765,5014888⟩,
  ⟨4798201,5014345⟩,
  ⟨4797637,5013803⟩,
  ⟨4797073,5013261⟩,
  ⟨4796511,5012721⟩,
  ⟨4795949,5012181⟩,
  ⟨4795388,5011641⟩,
  ⟨4794828,5011103⟩,
  ⟨4794268,5010565⟩,
  ⟨4793709,5010028⟩,
  ⟨4793151,5009491⟩,
  ⟨4792594,5008956⟩,
  ⟨4792037,5008421⟩,
  ⟨4791481,5007886⟩,
  ⟨4790925,5007352⟩,
  ⟨4790371,5006819⟩,
  ⟨4789817,5006287⟩,
  ⟨4789264,5005755⟩,
  ⟨4788711,5005224⟩,
  ⟨4788159,5004694⟩,
  ⟨4787608,5004165⟩,
  ⟨4787058,5003636⟩,
  ⟨4786508,5003107⟩,
  ⟨4785959,5002580⟩,
  ⟨4785411,5002053⟩,
  ⟨4784863,5001527⟩,
  ⟨4784316,5001001⟩,
  ⟨4783770,5000476⟩
]

theorem screenA322300Block00704_00736 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00704 screenA322300Boundary00736 screenA322300Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 704 screenA322300Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows00736_00768 : List CellEndpoint := [
  ⟨4783224,4999952⟩,
  ⟨4782680,4999428⟩,
  ⟨4782135,4998905⟩,
  ⟨4781592,4998383⟩,
  ⟨4781049,4997861⟩,
  ⟨4780507,4997340⟩,
  ⟨4779965,4996820⟩,
  ⟨4779424,4996300⟩,
  ⟨4778884,4995781⟩,
  ⟨4778345,4995263⟩,
  ⟨4777806,4994745⟩,
  ⟨4777268,4994228⟩,
  ⟨4776730,4993711⟩,
  ⟨4776193,4993196⟩,
  ⟨4775657,4992681⟩,
  ⟨4775122,4992166⟩,
  ⟨4774587,4991652⟩,
  ⟨4774052,4991139⟩,
  ⟨4773519,4990626⟩,
  ⟨4772986,4990114⟩,
  ⟨4772454,4989603⟩,
  ⟨4771922,4989092⟩,
  ⟨4771391,4988582⟩,
  ⟨4770861,4988072⟩,
  ⟨4770331,4987564⟩,
  ⟨4769802,4987055⟩,
  ⟨4769274,4986548⟩,
  ⟨4768746,4986041⟩,
  ⟨4768219,4985534⟩,
  ⟨4767692,4985028⟩,
  ⟨4767166,4984523⟩,
  ⟨4766641,4984019⟩
]

theorem screenA322300Block00736_00768 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00736 screenA322300Boundary00768 screenA322300Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 736 screenA322300Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows00768_00800 : List CellEndpoint := [
  ⟨4766117,4983515⟩,
  ⟨4765593,4983011⟩,
  ⟨4765069,4982509⟩,
  ⟨4764547,4982006⟩,
  ⟨4764024,4981505⟩,
  ⟨4763503,4981004⟩,
  ⟨4762982,4980504⟩,
  ⟨4762462,4980004⟩,
  ⟨4761942,4979505⟩,
  ⟨4761423,4979006⟩,
  ⟨4760905,4978508⟩,
  ⟨4760387,4978011⟩,
  ⟨4759870,4977514⟩,
  ⟨4759353,4977018⟩,
  ⟨4758837,4976522⟩,
  ⟨4758322,4976027⟩,
  ⟨4757807,4975533⟩,
  ⟨4757293,4975039⟩,
  ⟨4756780,4974546⟩,
  ⟨4756267,4974053⟩,
  ⟨4755754,4973561⟩,
  ⟨4755243,4973070⟩,
  ⟨4754731,4972579⟩,
  ⟨4754221,4972089⟩,
  ⟨4753711,4971599⟩,
  ⟨4753202,4971110⟩,
  ⟨4752693,4970621⟩,
  ⟨4752185,4970133⟩,
  ⟨4751677,4969645⟩,
  ⟨4751170,4969158⟩,
  ⟨4750664,4968672⟩,
  ⟨4750158,4968186⟩
]

theorem screenA322300Block00768_00800 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00768 screenA322300Boundary00800 screenA322300Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 768 screenA322300Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows00800_00832 : List CellEndpoint := [
  ⟨4749653,4967701⟩,
  ⟨4749148,4967216⟩,
  ⟨4748644,4966732⟩,
  ⟨4748140,4966249⟩,
  ⟨4747637,4965766⟩,
  ⟨4747135,4965283⟩,
  ⟨4746633,4964802⟩,
  ⟨4746132,4964320⟩,
  ⟨4745631,4963839⟩,
  ⟨4745131,4963359⟩,
  ⟨4744632,4962880⟩,
  ⟨4744133,4962400⟩,
  ⟨4743634,4961922⟩,
  ⟨4743137,4961444⟩,
  ⟨4742639,4960966⟩,
  ⟨4742143,4960489⟩,
  ⟨4741647,4960013⟩,
  ⟨4741151,4959537⟩,
  ⟨4740656,4959062⟩,
  ⟨4740162,4958587⟩,
  ⟨4739668,4958113⟩,
  ⟨4739174,4957639⟩,
  ⟨4738682,4957166⟩,
  ⟨4738189,4956693⟩,
  ⟨4737698,4956221⟩,
  ⟨4737206,4955750⟩,
  ⟨4736716,4955279⟩,
  ⟨4736226,4954808⟩,
  ⟨4735736,4954338⟩,
  ⟨4735247,4953869⟩,
  ⟨4734759,4953400⟩,
  ⟨4734271,4952931⟩
]

theorem screenA322300Block00800_00832 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00800 screenA322300Boundary00832 screenA322300Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 800 screenA322300Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows00832_00864 : List CellEndpoint := [
  ⟨4733784,4952464⟩,
  ⟨4733297,4951996⟩,
  ⟨4732811,4951529⟩,
  ⟨4732325,4951063⟩,
  ⟨4731840,4950597⟩,
  ⟨4731355,4950132⟩,
  ⟨4730871,4949667⟩,
  ⟨4730387,4949203⟩,
  ⟨4729904,4948739⟩,
  ⟨4729422,4948276⟩,
  ⟨4728940,4947813⟩,
  ⟨4728458,4947351⟩,
  ⟨4727977,4946889⟩,
  ⟨4727497,4946428⟩,
  ⟨4727017,4945967⟩,
  ⟨4726538,4945507⟩,
  ⟨4726059,4945047⟩,
  ⟨4725580,4944588⟩,
  ⟨4725102,4944130⟩,
  ⟨4724625,4943671⟩,
  ⟨4724148,4943214⟩,
  ⟨4723672,4942756⟩,
  ⟨4723196,4942300⟩,
  ⟨4722721,4941844⟩,
  ⟨4722246,4941388⟩,
  ⟨4721772,4940933⟩,
  ⟨4721298,4940478⟩,
  ⟨4720825,4940024⟩,
  ⟨4720352,4939570⟩,
  ⟨4719880,4939117⟩,
  ⟨4719408,4938664⟩,
  ⟨4718937,4938212⟩
]

theorem screenA322300Block00832_00864 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00832 screenA322300Boundary00864 screenA322300Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 832 screenA322300Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows00864_00896 : List CellEndpoint := [
  ⟨4718466,4937760⟩,
  ⟨4717996,4937308⟩,
  ⟨4717527,4936858⟩,
  ⟨4717057,4936407⟩,
  ⟨4716589,4935957⟩,
  ⟨4716120,4935508⟩,
  ⟨4715653,4935059⟩,
  ⟨4715185,4934611⟩,
  ⟨4714719,4934163⟩,
  ⟨4714252,4933715⟩,
  ⟨4713787,4933268⟩,
  ⟨4713321,4932822⟩,
  ⟨4712857,4932376⟩,
  ⟨4712392,4931930⟩,
  ⟨4711929,4931485⟩,
  ⟨4711465,4931040⟩,
  ⟨4711002,4930596⟩,
  ⟨4710540,4930152⟩,
  ⟨4710078,4929709⟩,
  ⟨4709617,4929266⟩,
  ⟨4709156,4928824⟩,
  ⟨4708695,4928382⟩,
  ⟨4708236,4927941⟩,
  ⟨4707776,4927500⟩,
  ⟨4707317,4927059⟩,
  ⟨4706858,4926619⟩,
  ⟨4706400,4926180⟩,
  ⟨4705943,4925741⟩,
  ⟨4705486,4925302⟩,
  ⟨4705029,4924864⟩,
  ⟨4704573,4924426⟩,
  ⟨4704117,4923989⟩
]

theorem screenA322300Block00864_00896 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00864 screenA322300Boundary00896 screenA322300Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 864 screenA322300Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows00896_00928 : List CellEndpoint := [
  ⟨4703662,4923552⟩,
  ⟨4703207,4923116⟩,
  ⟨4702753,4922680⟩,
  ⟨4702299,4922244⟩,
  ⟨4701846,4921809⟩,
  ⟨4701393,4921375⟩,
  ⟨4700940,4920941⟩,
  ⟨4700488,4920507⟩,
  ⟨4700037,4920074⟩,
  ⟨4699586,4919641⟩,
  ⟨4699135,4919209⟩,
  ⟨4698685,4918777⟩,
  ⟨4698235,4918345⟩,
  ⟨4697786,4917914⟩,
  ⟨4697337,4917484⟩,
  ⟨4696889,4917053⟩,
  ⟨4696441,4916624⟩,
  ⟨4695994,4916194⟩,
  ⟨4695547,4915766⟩,
  ⟨4695100,4915337⟩,
  ⟨4694654,4914909⟩,
  ⟨4694208,4914482⟩,
  ⟨4693763,4914055⟩,
  ⟨4693318,4913628⟩,
  ⟨4692874,4913202⟩,
  ⟨4692430,4912776⟩,
  ⟨4691987,4912350⟩,
  ⟨4691544,4911925⟩,
  ⟨4691101,4911501⟩,
  ⟨4690659,4911077⟩,
  ⟨4690218,4910653⟩,
  ⟨4689776,4910230⟩
]

theorem screenA322300Block00896_00928 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00896 screenA322300Boundary00928 screenA322300Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 896 screenA322300Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows00928_00960 : List CellEndpoint := [
  ⟨4689336,4909807⟩,
  ⟨4688895,4909384⟩,
  ⟨4688455,4908962⟩,
  ⟨4688016,4908541⟩,
  ⟨4687577,4908120⟩,
  ⟨4687138,4907699⟩,
  ⟨4686700,4907279⟩,
  ⟨4686262,4906859⟩,
  ⟨4685825,4906439⟩,
  ⟨4685388,4906020⟩,
  ⟨4684952,4905601⟩,
  ⟨4684516,4905183⟩,
  ⟨4684080,4904765⟩,
  ⟨4683645,4904348⟩,
  ⟨4683210,4903931⟩,
  ⟨4682776,4903514⟩,
  ⟨4682342,4903098⟩,
  ⟨4681908,4902682⟩,
  ⟨4681475,4902267⟩,
  ⟨4681042,4901852⟩,
  ⟨4680610,4901437⟩,
  ⟨4680178,4901023⟩,
  ⟨4679747,4900609⟩,
  ⟨4679316,4900196⟩,
  ⟨4678885,4899783⟩,
  ⟨4678455,4899370⟩,
  ⟨4678026,4898958⟩,
  ⟨4677596,4898546⟩,
  ⟨4677167,4898135⟩,
  ⟨4676739,4897724⟩,
  ⟨4676311,4897314⟩,
  ⟨4675883,4896903⟩
]

theorem screenA322300Block00928_00960 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00928 screenA322300Boundary00960 screenA322300Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 928 screenA322300Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows00960_00992 : List CellEndpoint := [
  ⟨4675456,4896494⟩,
  ⟨4675029,4896084⟩,
  ⟨4674602,4895675⟩,
  ⟨4674176,4895267⟩,
  ⟨4673751,4894858⟩,
  ⟨4673326,4894451⟩,
  ⟨4672901,4894043⟩,
  ⟨4672476,4893636⟩,
  ⟨4672052,4893229⟩,
  ⟨4671629,4892823⟩,
  ⟨4671205,4892417⟩,
  ⟨4670783,4892012⟩,
  ⟨4670360,4891607⟩,
  ⟨4669938,4891202⟩,
  ⟨4669517,4890798⟩,
  ⟨4669095,4890394⟩,
  ⟨4668674,4889990⟩,
  ⟨4668254,4889587⟩,
  ⟨4667834,4889184⟩,
  ⟨4667414,4888782⟩,
  ⟨4666995,4888380⟩,
  ⟨4666576,4887978⟩,
  ⟨4666158,4887577⟩,
  ⟨4665740,4887176⟩,
  ⟨4665322,4886775⟩,
  ⟨4664905,4886375⟩,
  ⟨4664488,4885975⟩,
  ⟨4664071,4885576⟩,
  ⟨4663655,4885177⟩,
  ⟨4663239,4884778⟩,
  ⟨4662824,4884380⟩,
  ⟨4662409,4883982⟩
]

theorem screenA322300Block00960_00992 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00960 screenA322300Boundary00992 screenA322300Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 960 screenA322300Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows00992_01024 : List CellEndpoint := [
  ⟨4661994,4883585⟩,
  ⟨4661580,4883188⟩,
  ⟨4661166,4882791⟩,
  ⟨4660753,4882394⟩,
  ⟨4660340,4881998⟩,
  ⟨4659927,4881603⟩,
  ⟨4659515,4881207⟩,
  ⟨4659103,4880812⟩,
  ⟨4658691,4880418⟩,
  ⟨4658280,4880023⟩,
  ⟨4657869,4879630⟩,
  ⟨4657459,4879236⟩,
  ⟨4657049,4878843⟩,
  ⟨4656639,4878450⟩,
  ⟨4656230,4878058⟩,
  ⟨4655821,4877666⟩,
  ⟨4655412,4877274⟩,
  ⟨4655004,4876883⟩,
  ⟨4654596,4876492⟩,
  ⟨4654189,4876101⟩,
  ⟨4653782,4875711⟩,
  ⟨4653375,4875321⟩,
  ⟨4652969,4874931⟩,
  ⟨4652563,4874542⟩,
  ⟨4652157,4874153⟩,
  ⟨4651752,4873765⟩,
  ⟨4651347,4873377⟩,
  ⟨4650943,4872989⟩,
  ⟨4650539,4872602⟩,
  ⟨4650135,4872215⟩,
  ⟨4649731,4871828⟩,
  ⟨4649328,4871441⟩
]

theorem screenA322300Block00992_01024 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00992 screenA322300Boundary01024 screenA322300Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 992 screenA322300Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows00512_00576 : List CellEndpoint := screenA322300Rows00512_00544++screenA322300Rows00544_00576
theorem screenA322300Block00512_00576 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00512 screenA322300Boundary00576 screenA322300Rows00512_00576 :=
  screenA322300Block00512_00544.append screenA322300Block00544_00576

def screenA322300Rows00576_00640 : List CellEndpoint := screenA322300Rows00576_00608++screenA322300Rows00608_00640
theorem screenA322300Block00576_00640 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00576 screenA322300Boundary00640 screenA322300Rows00576_00640 :=
  screenA322300Block00576_00608.append screenA322300Block00608_00640

def screenA322300Rows00512_00640 : List CellEndpoint := screenA322300Rows00512_00576++screenA322300Rows00576_00640
theorem screenA322300Block00512_00640 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00512 screenA322300Boundary00640 screenA322300Rows00512_00640 :=
  screenA322300Block00512_00576.append screenA322300Block00576_00640

def screenA322300Rows00640_00704 : List CellEndpoint := screenA322300Rows00640_00672++screenA322300Rows00672_00704
theorem screenA322300Block00640_00704 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00640 screenA322300Boundary00704 screenA322300Rows00640_00704 :=
  screenA322300Block00640_00672.append screenA322300Block00672_00704

def screenA322300Rows00704_00768 : List CellEndpoint := screenA322300Rows00704_00736++screenA322300Rows00736_00768
theorem screenA322300Block00704_00768 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00704 screenA322300Boundary00768 screenA322300Rows00704_00768 :=
  screenA322300Block00704_00736.append screenA322300Block00736_00768

def screenA322300Rows00640_00768 : List CellEndpoint := screenA322300Rows00640_00704++screenA322300Rows00704_00768
theorem screenA322300Block00640_00768 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00640 screenA322300Boundary00768 screenA322300Rows00640_00768 :=
  screenA322300Block00640_00704.append screenA322300Block00704_00768

def screenA322300Rows00512_00768 : List CellEndpoint := screenA322300Rows00512_00640++screenA322300Rows00640_00768
theorem screenA322300Block00512_00768 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00512 screenA322300Boundary00768 screenA322300Rows00512_00768 :=
  screenA322300Block00512_00640.append screenA322300Block00640_00768

def screenA322300Rows00768_00832 : List CellEndpoint := screenA322300Rows00768_00800++screenA322300Rows00800_00832
theorem screenA322300Block00768_00832 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00768 screenA322300Boundary00832 screenA322300Rows00768_00832 :=
  screenA322300Block00768_00800.append screenA322300Block00800_00832

def screenA322300Rows00832_00896 : List CellEndpoint := screenA322300Rows00832_00864++screenA322300Rows00864_00896
theorem screenA322300Block00832_00896 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00832 screenA322300Boundary00896 screenA322300Rows00832_00896 :=
  screenA322300Block00832_00864.append screenA322300Block00864_00896

def screenA322300Rows00768_00896 : List CellEndpoint := screenA322300Rows00768_00832++screenA322300Rows00832_00896
theorem screenA322300Block00768_00896 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00768 screenA322300Boundary00896 screenA322300Rows00768_00896 :=
  screenA322300Block00768_00832.append screenA322300Block00832_00896

def screenA322300Rows00896_00960 : List CellEndpoint := screenA322300Rows00896_00928++screenA322300Rows00928_00960
theorem screenA322300Block00896_00960 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00896 screenA322300Boundary00960 screenA322300Rows00896_00960 :=
  screenA322300Block00896_00928.append screenA322300Block00928_00960

def screenA322300Rows00960_01024 : List CellEndpoint := screenA322300Rows00960_00992++screenA322300Rows00992_01024
theorem screenA322300Block00960_01024 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00960 screenA322300Boundary01024 screenA322300Rows00960_01024 :=
  screenA322300Block00960_00992.append screenA322300Block00992_01024

def screenA322300Rows00896_01024 : List CellEndpoint := screenA322300Rows00896_00960++screenA322300Rows00960_01024
theorem screenA322300Block00896_01024 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00896 screenA322300Boundary01024 screenA322300Rows00896_01024 :=
  screenA322300Block00896_00960.append screenA322300Block00960_01024

def screenA322300Rows00768_01024 : List CellEndpoint := screenA322300Rows00768_00896++screenA322300Rows00896_01024
theorem screenA322300Block00768_01024 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00768 screenA322300Boundary01024 screenA322300Rows00768_01024 :=
  screenA322300Block00768_00896.append screenA322300Block00896_01024

def screenA322300Rows00512_01024 : List CellEndpoint := screenA322300Rows00512_00768++screenA322300Rows00768_01024
theorem screenA322300Block00512_01024 : GridCertificateBlock screenA322300Parameters screenA322300Boundary00512 screenA322300Boundary01024 screenA322300Rows00512_01024 :=
  screenA322300Block00512_00768.append screenA322300Block00768_01024

end V8.RealModel.ScreenGrid
